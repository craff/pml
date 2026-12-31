(** From LLVM to the executable, with [clang]. *)

open Extra
open Ir
open Llvm

let clang = ref "clang"

(** For another system, the headers and the libraries are the ones of zig, which also links the
    program. *)
let zig = ref "zig"

let contains l s =
  let n = String.length s in
  let rec fn i = i + n <= String.length l && (String.sub l i n = s || fn (i + 1)) in
  fn 0

(** Replace the names of the variables of a line of LLVM code. *)
let map_names f l =
  let n = String.length l in
  let b = Buffer.create (2 * n) in
  let is_name c = match c with
    | 'a'..'z' | 'A'..'Z' | '0'..'9' | '-' | '_' | '.' | '$' -> true
    | _                                                      -> false
  in
  let rec fn i =
    if i < n then
      if l.[i] <> '%' then (Buffer.add_char b l.[i]; fn (i+1)) else
        let j = ref (i+1) in
        while !j < n && is_name l.[!j] do incr j done;
        Buffer.add_string b (f (String.sub l i (!j - i))); fn !j
  in
  fn 0; Buffer.contents b

(** The addresses inside the blocks are computed again just before each use. Otherwise
    LLVM may keep one of them during a call, and give its position to the GC, which only
    knows the addresses of the blocks. *)
let sink_addresses : string list -> string list = fun lines ->
  let addresses = Hashtbl.create 101 in
  let find l = match String.split_on_char ' ' (String.trim l) with
    | x :: "=" :: "getelementptr" :: _ when contains l ", ptr addrspace(1) %" ->
       let i = String.index l '=' in
       Hashtbl.replace addresses x (String.sub l i (String.length l - i))
    | _ -> ()
  in
  List.iter find lines;
  let copies = ref [] in
  let rec copy x = match Hashtbl.find_opt addresses x with
    | None   -> x
    | Some e ->
       let e = map_names copy e in
       let y = Printf.sprintf "%%address.%d" (new_id ()) in
       copies := Printf.sprintf "  %s %s" y e :: !copies; y
  in
  let line l =
    let is_address = match String.split_on_char ' ' (String.trim l) with
      | x :: "=" :: _ -> Hashtbl.mem addresses x
      | _             -> false
    in
    if is_address || contains l " = phi " then [l] else
      (copies := []; let l = map_names copy l in List.rev (l :: !copies))
  in
  if Hashtbl.length addresses = 0 then lines else List.concat_map line lines

(** Definition of a structure that contains addresses, in the optimised code. *)
type structure =
  | Phi    of (string * string) list   (** values and blocks *)
  | Insert of string * int * string    (** another structure, and a new field *)
  | Choice of string * string * string (** condition, and two structures *)
  | Result                             (** result of a function *)

(** Divide a list at the commas that are not between parentheses. *)
let split_commas s =
  let n = String.length s in
  let rec fn start depth i =
    if i = n then [String.sub s start (n - start)] else
      match s.[i] with
      | '(' | '{' | '[' -> fn start (depth + 1) (i + 1)
      | ')' | '}' | ']' -> fn start (depth - 1) (i + 1)
      | ',' when depth = 0 -> String.sub s start (i - start) :: fn (i + 1) 0 (i + 1)
      | _   -> fn start depth (i + 1)
  in
  List.map String.trim (fn 0 0 0)

(** The GC only updates the addresses which are not in a structure. So the structures are
    replaced by their fields, except to return them. The fields of the result of a function
    are read just after the call. *)
let remove_structures : string list -> string list = fun lines ->
  let after s k = String.trim (String.sub s k (String.length s - k)) in
  (* the content of the brackets at the beginning of [s], and what is after *)
  let inside s =
    let rec close depth i = match s.[i] with
      | '(' | '{' | '[' -> close (depth + 1) (i + 1)
      | ')' | '}' | ']' -> if depth = 1 then i else close (depth - 1) (i + 1)
      | _               -> close depth (i + 1)
    in
    let k = close 0 0 in
    (String.sub s 1 (k - 1), after s (k + 1))
  in
  (* [prefix ty rest], when [ty] is a structure with addresses *)
  let operand prefix l =
    let n = String.length prefix in
    if String.length l > n && String.sub l 0 n = prefix && l.[n] = '{' then
      let (ty, rest) = inside (after l n) in
      if contains ty "ptr addrspace(1)" then Some (split_commas ty, rest) else None
    else None
  in
  let definition l = match String.index_opt l '=' with
    | Some i when l.[0] = '%' -> Some (String.trim (String.sub l 0 i), after l (i + 1))
    | _                       -> None
  in
  let without ty v = after v (String.length ty) in
  let table = Hashtbl.create 101 and names = Hashtbl.create 101 in
  let find l =
    let l = String.trim l in
    match definition l with
    | None       -> ()
    | Some (x,d) ->
       let add tys s = Hashtbl.replace table x (tys, s) in
       match operand "phi " d with
       | Some (tys, l) ->
          let case c = match split_commas (fst (inside c)) with
            | [v;b] -> (v, b)
            | _     -> assert false
          in
          add tys (Phi (List.map case (split_commas l)))
       | None ->
       match operand "insertvalue " d with
       | Some (tys, l) ->
          (match split_commas l with
           | [y; v; i] ->
              let i = int_of_string i in add tys (Insert (y, i, without (List.nth tys i) v))
           | _         -> assert false)
       | None ->
       if String.length d > 7 && String.sub d 0 7 = "select " && contains d "{" then
         match split_commas (after d 7) with
         (* there may be metadata after *)
         | c :: a :: b :: _ ->
            (match (operand "" a, operand "" b) with
             | (Some (tys,a), Some (_,b)) -> add tys (Choice (c, a, b))
             | _                          -> ())
         | _         -> assert false
  in
  List.iter find lines;
  let name x i = Printf.sprintf "%%part.%s.%d" (String.sub x 1 (String.length x - 1)) i in
  let results = Hashtbl.create 101 in
  let rec field tys x i =
    if x.[0] = '{' then without (List.nth tys i) (List.nth (split_commas (fst (inside x))) i)
    else if x.[0] <> '%' then x else
      match Hashtbl.find_opt table x with
      | Some (_, Insert (y,j,v))    -> if i = j then v else field tys y i
      | Some (_, (Phi _ | Choice _)) -> name x i
      | Some (_, Result) | None     ->
         if not (List.mem_assoc i (Hashtbl.find_all results x)) then
           Hashtbl.add results x (i, tys);
         name x i
  in
  let type_name tys = "{ " ^ String.concat ", " tys ^ " }" in
  (* the values without a name must keep their number *)
  let removed x l = if x.[1] >= '0' && x.[1] <= '9' then [x ^ " = add i64 0, 0"] @ l else l in
  let line l0 =
    let l = String.trim l0 in
    match operand "ret " l with
    | Some (tys, x) when Hashtbl.mem table x ->
       let add (r, i, l) ty =
         let y = Printf.sprintf "%%return.%d" (new_id ()) in
         (y, i + 1, Printf.sprintf "  %s = insertvalue %s %s, %s %s, %d" y (type_name tys) r ty
                      (field tys x i) i :: l)
       in
       let (r, _, l) = List.fold_left add ("undef", 0, []) tys in
       List.rev (Printf.sprintf "  ret %s %s" (type_name tys) r :: l)
    | _ ->
    match definition l with
    | None       -> [l0]
    | Some (x,d) ->
       match (Hashtbl.find_opt table x, operand "extractvalue " d) with
       | (Some (tys, Phi l), _)          ->
          let part i ty =
            let case (v,b) = Printf.sprintf "[ %s, %s ]" (field tys v i) b in
            Printf.sprintf "  %s = phi %s %s" (name x i) ty
              (String.concat ", " (List.map case l))
          in
          removed x (List.mapi part tys)
       | (Some (tys, Choice (c,a,b)), _) ->
          let part i ty =
            Printf.sprintf "  %s = select %s, %s %s, %s %s" (name x i) c ty (field tys a i)
              ty (field tys b i)
          in
          removed x (List.mapi part tys)
       | (Some (_, Insert _), _)         -> removed x []
       | (_, Some (tys, l))              ->
          (match split_commas l with
           | [y; i] ->
              Hashtbl.replace names x (field tys y (int_of_string i)); removed x []
           | _      -> assert false)
       | _                               -> [l0]
  in
  let lines = List.concat_map line lines in
  let rec rename x = match Hashtbl.find_opt names x with
    | Some v -> map_names rename v
    | None   -> x
  in
  let line l =
    let is_removed = match definition l with
      | Some (x,_) -> Hashtbl.mem names x
      | None       -> false
    in
    let l = if is_removed || Hashtbl.length names = 0 then l else map_names rename l in
    match definition (String.trim l) with
    | Some (x,_) ->
       let read (i, tys) =
         Printf.sprintf "  %s = extractvalue %s %s, %d" (name x i) (type_name tys) x i in
       l :: List.map read (Hashtbl.find_all results x)
    | None       -> [l]
  in
  List.concat_map line lines

(** Some calls do not need an entry in the tables of the GC, and would not be tail calls
    with one. This can only be said after the optimisations, because these calls may be
    inlined. *)
let mark_leaf l =
  if contains l " musttail call " then
    let i = String.rindex l ')' + 1 in
    String.sub l 0 i ^ " \"gc-leaf-function\"" ^ String.sub l i (String.length l - i)
  else l

(** Changes in the optimised code, before the tables of the GC are built. *)
let prepare_gc src dst =
  let ic = open_in src in
  let ch = open_out dst in
  let print l = output_string ch l; output_char ch '\n' in
  let func = ref [] in
  begin
    try while true do
      let l = mark_leaf (input_line ic) in
      if l = "}" then
        (List.iter print (sink_addresses (remove_structures (List.rev !func)));
         print l; func := [])
      else func := l :: !func
    done with End_of_file ->
      List.iter print (List.rev !func); close_in ic; close_out ch
  end

(** On Windows, the functions of the program keep the conventions of the other systems: all
    their arguments are in registers. The runtime declares the same with [API]. *)
let for_windows =
  "/frameaddress/s/\\(i32( 0)?\\)/()/; s/frameaddress/addressofreturnaddress/; \
   /^attributes #0/s/nounwind/nounwind noredzone/; \
   /@llvm[.]| asm |preserve_mostcc/!s/^( .*) call /\\1 call x86_64_sysvcc /; \
   /@llvm[.]|preserve_mostcc/!s/^(define( internal)?|declare) /\\1 x86_64_sysvcc /"

let lines cmd =
  let ch = Unix.open_process_in cmd in
  let rec fn ls = match input_line ch with
    | l                     -> fn (l :: ls)
    | exception End_of_file -> ignore (Unix.close_process_in ch); List.rev ls
  in
  fn []

(** The commands to compile and to link for the target. *)
let commands () =
  if !System.target = "" then (!clang, !clang) else
    let zig = Printf.sprintf "%s cc -target %s" !zig (Filename.quote !System.target) in
    let search re = lines (Printf.sprintf "%s -E -v -xc /dev/null 2>&1 | sed -n '%s'" zig re) in
    let headers = search "s,^ \\(/[^\"]*/libc/include/.*\\),\\1,p" in
    match search "s/^Target: //p" with
    | full::_ when headers <> [] ->
        let fn dir = " -isystem " ^ Filename.quote dir in
        (Printf.sprintf "%s -target %s -nostdlibinc%s" !clang full
           (String.concat "" (List.map fn headers)), zig)
    | _                          ->
        Output.err_msg "zig is missing (option --zig), or it does not know the target %s." !System.target;
        exit 1

(** Compile and link the program [src]. *)
let link externs src exe =
  let (clang, linker) = commands () in
  let tmp = Filename.temp_file "pml" "" in
  let q = Filename.quote in
  let file s = tmp ^ s in
  let run fmt =
    Printf.ksprintf (fun cmd ->
      if Sys.command cmd <> 0 then
        (Output.err_msg "This command failed: %s" cmd; exit 1)) fmt
  in
  let ch = open_out (file ".c") in
  let ic = open_in src in
  if input_line ic = "; PARALLEL" then output_string ch "#define PARALLEL\n";
  close_in ic;
  output_string ch Runtime.code; close_out ch;
  run "%s %s -Xclang -disable-llvm-passes -fno-strict-aliasing -fno-pic -pthread -mno-red-zone -fms-extensions \
       -emit-llvm -S %s -o %s" clang !level (q (file ".c")) (q (file "0.ll"));
  (* otherwise they cannot be inlined in the functions of the program *)
  let without_target src dst =
    run "sed -E 's/ \"(target-cpu|target-features|tune-cpu)\"=\"[^\"]*\"//g' %s > %s"
      (q (file src)) (q (file dst)) in
  without_target "0.ll" ".ll";
  let triple = lines ("grep '^target triple' " ^ q (file "0.ll")) in
  let is s = List.exists (fun l -> contains l s) triple in
  let src = if not (is "windows") then src else
    (run "sed -E '%s' %s > %s" for_windows (q src) (q (file "")); file "") in
  let stubs = if externs = [] then "" else
    begin
      let write name code = let ch = open_out (file name) in output_string ch code; close_out ch in
      write "c.cpp" (C_stubs.check externs);
      if Sys.command (Printf.sprintf "%s -std=c++14 -nostdinc++ %s -fsyntax-only %s" clang
                        "-Werror=conversion -Werror=sign-conversion" (q (file "c.cpp"))) <> 0 then
        (Output.err_msg "The types of these functions of C are not the ones of the program."; exit 1);
      write "c.c" (C_stubs.code externs);
      run "%s %s -Xclang -disable-llvm-passes -fno-pic -emit-llvm -S %s -o %s" clang !level
        (q (file "c.c")) (q (file "c0.ll"));
      without_target "c0.ll" "c.ll"; Sys.remove (file "c.cpp"); Sys.remove (file "c.c"); Sys.remove (file "c0.ll");
      q (file "c.ll")
    end in
  run "llvm-link -suppress-warnings %s %s %s -o %s"
    (q (file ".ll")) stubs (q src) (q (file "1.bc"));
  if stubs <> "" then Sys.remove (file "c.ll");
  (* This pass removes unused results from functions which end with [musttail], and the
     code is not valid any more. *)
  let passes = String.concat "" (lines (Printf.sprintf
    "opt -passes='internalize,default<%s>' -print-pipeline-passes -disable-output \
     /dev/null | sed 's/deadargelim,//g'" (String.sub !level 1 (String.length !level - 1)))) in
  (* the bounds of the arrays only leave the loops after the first vectorisation *)
  let passes =
    if !level = "-O0" || !level = "-O1" then passes else
      passes ^ ",function(loop-vectorize,instcombine,simplifycfg)" in
  run "opt -passes=%s -internalize-public-api-list=main \
       -vectorize-slp=false -S %s -o %s"
    (q passes) (q (file "1.bc")) (q (file "2.ll"));
  prepare_gc (file "2.ll") (file "3.ll");
  run "opt -passes='rewrite-statepoints-for-gc,function(early-cse,simplifycfg)' %s -o %s"
    (q (file "3.ll")) (q (file "4.bc"));
  (* the addresses of a program are not fixed on macOS *)
  let (code, exe_options) = if is "macos" then ("", "-Wl,-undefined,dynamic_lookup")
                            else if is "windows" then ("", "")
                            else ("-relocation-model=static", "-no-pie") in
  (* the GC needs the frame pointer to find the return addresses *)
  let frames = if is "\"x86_64" then "" else "--frame-pointer=all" in
  run "llc %s %s %s -filetype=obj %s -o %s" !level code frames
    (q (file "4.bc")) (q (file ".o"));
  let libs = if is "windows" then "-lm -lws2_32 -lntdll" else "-lm" in
  run "%s %s -pthread %s -o %s %s" linker exe_options (q (file ".o")) (q exe) libs;
  List.iter (fun s -> Sys.remove (file s))
    [""; ".c"; "0.ll"; ".ll"; "1.bc"; "2.ll"; "3.ll"; "4.bc"; ".o"]
