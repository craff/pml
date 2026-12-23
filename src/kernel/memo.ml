(** What is saved in ".mem" files to type faster a file that was already typed:
    the choice between strong and weak applications and the proofs found by
    auto. The files are in ASCII, so that they do not depend upon the binary. *)

open Extra
open Bindlib
open Sorts
open Pos
open Ast
open Compare
open Output

(** {6 Strong and weak applications} *)

(** Raised when the memo does not correspond to the term. *)
exception Bad_memo

let log_memo = Log.register 'm' (Some "mem") "memo informations"
let log_memo = Log.(log_memo.p)

type lr = L | R
type path = Rc of string | Ap of lr | Ca of string | Cm | Df
type memo_info =
  | NoInfo
  | Weak   (* weak application: the strong one failed *)
  | OpDf   (* open a definition: its type is not enough *)
type memo_tbl = { info  : memo_info ref
                ; below : memo_node ref }
and memo_node = MNil
              | MApp of memo_tbl * memo_tbl
              | MCas of memo_tbl * (string * memo_tbl) list
              | MRec of (string * memo_tbl) list
              | MDf  of memo_tbl

type memo_tmp = (memo_tbl * path list)

let empty_memo_tbl () = { info  = ref NoInfo
                        ; below = ref MNil }

let print_path ch = function
  | Rc l -> Format.fprintf ch "Rc(%s)" l
  | Ca l -> Format.fprintf ch "Ca(%s)" l
  | Cm   -> Format.fprintf ch "Cm"
  | Ap L -> Format.fprintf ch "ApL"
  | Ap R -> Format.fprintf ch "ApR"
  | Df   -> Format.fprintf ch "Df"

let print_paths ch ls =
  List.iter (print_path ch) ls

let print_info ch = function
  | Weak   -> Format.fprintf ch "Weak"
  | OpDf   -> Format.fprintf ch "OPDf"
  | NoInfo -> Format.fprintf ch "?"

let print_memo ch tbl =
  let rec fn ps tbl =
    if !(tbl.info) <> NoInfo then
      Format.fprintf ch "%a => %a\n"
        print_paths (List.rev ps) print_info !(tbl.info);
    match !(tbl.below) with
    | MNil        -> ()
    | MApp(t1,t2) -> fn ((Ap L)::ps) t1; fn ((Ap R)::ps) t2
    | MCas(m,ms)  -> fn (Cm::ps) m; List.iter (fun (l,m) -> fn (Ca l::ps) m) ms
    | MRec(ms)    -> List.iter (fun (l,m) -> fn (Rc l::ps) m) ms
    | MDf(m)      -> fn (Df::ps) m
  in
  fn [] tbl

(** move one level down into the memo, if possible *)
let memo_move : memo_tbl -> path -> memo_tbl = fun tbl p ->
  match !(tbl.below), p with
  | MNil       , _    -> raise Not_found
  | MApp(t1,t2), Ap L -> t1
  | MApp(t1,t2), Ap R -> t2
  | MCas(m,ms) , Cm   -> m
  | MCas(m,ms) , Ca n -> List.assoc n ms
  | MRec(ms)   , Rc n -> List.assoc n ms
  | MDf(m)     , Df   -> m
  | _          , _    -> raise Bad_memo

let memo_create : memo_tbl -> path -> memo_tbl = fun tbl p ->
  try memo_move tbl p
  with Not_found ->
    let nm = empty_memo_tbl in
    let open UTimed in
    begin
      match !(tbl.below), p with
      | MNil      , Ap _ -> tbl.below := MApp(nm (), nm ())
      | MNil      , Cm   -> tbl.below := MCas(nm (), [])
      | MNil      , Ca n -> tbl.below := MCas(nm (), [n, nm ()])
      | MCas(m,ms), Ca n -> tbl.below := MCas(m, (n, nm ())::ms)
      | MNil      , Rc n -> tbl.below := MRec([n, nm ()])
      | MRec(ms)  , Rc n -> tbl.below := MRec((n, nm ())::ms)
      | MNil      , Df   -> tbl.below := MDf(nm ())
      | _         , _    -> assert false
    end;
    try memo_move tbl p with Not_found -> assert false

let memo_find   : memo_tmp -> memo_info = fun (tbl, ps) ->
  try
    log_memo "memo is\n%a" print_memo tbl;
    log_memo "search memo for %a" print_paths (List.rev ps);
    let tbl = List.fold_left memo_move tbl (List.rev ps) in
    let r = !(tbl.info) in
    if r <> NoInfo then
      begin
        log_memo "memo is\n%a" print_memo tbl;
        log_memo "found memo %a at %a" print_info r print_paths (List.rev ps);
      end;
    r
  with Not_found -> NoInfo

let memo_insert : memo_tmp -> memo_info -> unit = fun (tbl, ps) info ->
  log_memo "memo is\n%a" print_memo tbl;
  log_memo "insert memo %a at %a" print_info info print_paths (List.rev ps);
  let tbl = List.fold_left memo_create tbl (List.rev ps) in
  let open UTimed in
  tbl.info := info

(** {6 Proofs} *)

(** The two numbers are the levels needed for a proof or the levels for which
    there is no proof. *)
type 'a result =
  | Proof  of (int * int) * 'a
  | Failed of int * int

(** Results with a key for each goal, in the order they were found. *)
type saved = (string * string result) list

type proofs =
  { old_proofs  : (string, string result) Hashtbl.t
  ; mutable new_proofs : saved }

let make_proofs : saved -> proofs = fun l ->
  let old_proofs = Hashtbl.create 17 in
  (* the first one is found first by [Hashtbl.find] *)
  List.iter (fun (k,r) -> Hashtbl.add old_proofs k r) (List.rev l);
  { old_proofs; new_proofs = [] }

let new_proofs : proofs -> saved = fun ps -> List.rev ps.new_proofs

(** A goal: its key and the witnesses of its context, that are saved as numbers. *)
type goal = { key : string; wits : sorted_ex array }
and sorted_ex = Ex : 'a sort * 'a ex loc -> sorted_ex

let memo_goal : Print.pretty list -> term -> prop -> goal = fun facts t ty ->
  let wits = ref [] in
  let add : type a. a ex loc -> unit = fun e ->
    let (s,e) = Ast.sort e in
    let same (Ex(s',e')) = match eq_sort s s' with
      | Eq.Eq  -> eq_expr e e'
      | Eq.NEq -> false
    in
    if not (List.exists same !wits) then wits := Ex(s,e) :: !wits
  in
  let open Iter in
  let iterator : type a. recall -> a ex loc -> unit = fun {default; _} e ->
    match e.elt with
    | VWit _ | UWit _ | EWit _ -> add e
    | FixY _ | VDef _          -> add e
    | _                        -> default e
  in
  let iterator =
    { iterator; doclosed = true; dofixpnt = true; doepsiln = false } in
  let iter : type a. a ex loc -> unit = fun e -> iter iterator e in
  let fact = function
    | Print.Rela(Equiv(t,_,u)) -> iter t; iter u
    | Print.Rela(NoBox v)      -> iter v
    | Print.CPrj(v,_,w)        -> iter v; iter w
    | Print.Decl(v,_)          -> iter v
    | Print.Posi _             -> ()
  in
  List.iter fact facts; iter t; iter ty;
  (* the numbers of the unification variables depend upon the memo *)
  let b = Buffer.create 256 in
  let rec add_text = function
    | []     -> ()
    | s :: l -> let is_digit c = '0' <= c && c <= '9' in
                let i = ref 0 in
                while !i < String.length s && is_digit s.[!i] do incr i done;
                Buffer.add_string b (String.sub s !i (String.length s - !i));
                Buffer.add_char b '?'; add_text l
  in
  let text = Format.asprintf "%a : %a" Print.ex t Print.ex ty in
  (match String.split_on_char '?' text with
   | []     -> ()
   | s :: l -> Buffer.add_string b s; add_text l);
  { key = String.sub (Digest.to_hex (Digest.string (Buffer.contents b))) 0 16
  ; wits = Array.of_list (List.rev !wits) }

(** Raised when a term can not be saved. *)
exception Not_saved

(** Terms are written in prefix notation, with a space after each token. Bound
    variables are numbered from the outermost. *)
let write_term : goal -> term -> term -> string = fun g leaf t ->
  let b = Buffer.create 1024 in
  let out s = Buffer.add_string b s; Buffer.add_char b ' ' in
  let num n = out (string_of_int n) in
  let find : type a. a ex loc -> int = fun e ->
    let (s,e) = Ast.sort e in
    let rec fn i =
      if i >= Array.length g.wits then raise Not_found;
      let Ex(s',e') = g.wits.(i) in
      match eq_sort s s' with
      | Eq.Eq when eq_expr e e' -> i
      | _                       -> fn (i+1)
    in
    fn 0
  in
  let wit : type a. a ex loc -> unit = fun e -> match find e with
    | i                   -> out "w"; num i
    | exception Not_found -> raise Not_saved
  in
  (* a witness out of the context may be equal to a term *)
  let def v = match v.elt with
    | VWit w -> (match find v with
                 | exception Not_found ->
                    (match !(w.valu) with (_,{elt = Memb(u,_)},_) -> Some u
                                        | _                       -> None)
                 | _                   -> None)
    | _      -> None
  in
  let rec term xs t =
    if t == leaf then out "." else
    match (Norm.whnf t).elt with
    | Valu v       ->
       (match def (Norm.whnf v) with
        | Some u -> term xs u
        | None   -> out "v"; valu xs v)
    | Appl(t,u,l)  -> out (if l = Lazy then "f" else "a"); term xs t; term xs u
    | Proj(v,l)    -> out "p"; out l.elt; valu xs v
    | Case(v,m)    ->
       out "c"; valu xs v; num (A.length m);
       A.iter (fun c (_,f) -> out c; bndr xs f) m
    | Hint(_,t)    -> term xs t
    | FixY _       -> wit t
    | _            -> raise Not_saved
  and bndr xs f =
    let (x,t) = bndr_open f in
    out (name_of x); term (xs @ [x]) t
  and valu xs v = match (Norm.whnf v).elt with
    | Vari(V,x)    ->
       let rec fn i = function
         | []    -> raise Not_saved
         | y::ys -> if eq_vars x y then (out "x"; num i) else fn (i+1) ys
       in
       fn 0 xs
    | VDef d       ->
       (match Env.find_value d.value_name.elt with
        | d' when Lazy.(force d'.value_hash = force d.value_hash) -> out "d"; out d.value_name.elt
        (* another definition with the same name *)
        | _ | exception Not_found -> wit v)
    | Cons(c,v)    -> out "k"; out c.elt; valu xs v
    | Reco m       ->
       out "r"; num (A.length m);
       A.iter (fun l (_,v) -> out l; valu xs v) m
    | LAbs(None,f,NoLz) -> out "l"; bndr xs f
    | _            -> wit v
  in
  term [] t; Buffer.contents b

(** Read tokens from a string. *)
let reader : string -> unit -> string = fun s ->
  let pos = ref 0 in
  fun () ->
    match String.index_from_opt s !pos ' ' with
    | None   -> raise Not_saved
    | Some i -> let r = String.sub s !pos (i - !pos) in pos := i+1; r

let read_term : goal -> string -> term -> term = fun g s leaf ->
  let tok = reader s in
  let num () = try int_of_string (tok ()) with Failure _ -> raise Not_saved in
  let get tbl i = try List.nth tbl i with _ -> raise Not_saved in
  let wit : type a. a sort -> a ebox = fun s ->
    let i = num () in
    if i < 0 || i >= Array.length g.wits then raise Not_saved;
    let Ex(s',e) = g.wits.(i) in
    match eq_sort s s' with
    | Eq.Eq  -> box e
    | Eq.NEq -> raise Not_saved
  in
  let rec term xs = match tok () with
    | "." -> box leaf
    | "v" -> Ast.valu no_pos (valu xs)
    | "a" -> let t = term xs in let u = term xs in appl no_pos NoLz t u
    | "f" -> let t = term xs in let u = term xs in appl no_pos Lazy t u
    | "p" -> let l = none (tok ()) in proj no_pos (valu xs) l
    | "c" ->
       let v = valu xs in
       let rec fn m n =
         if n = 0 then m else
           let c = tok () in
           let (x,f) = bndr xs in
           fn (A.add c (no_pos, x, f) m) (n-1)
       in
       case no_pos v (fn A.empty (num ()))
    | "w" -> wit T
    | _   -> raise Not_saved
  (* the body must be read now, not when the variable is given *)
  and bndr xs =
    let name = none (tok ()) in
    let x = new_var (mk_free V) name.elt in
    let t = term (xs @ [vari no_pos x]) in
    (name, fun y -> box_apply2 (fun f y -> subst f y) (bind_var x t) (box_var y))
  and valu xs = match tok () with
    | "x" -> get xs (num ())
    | "d" -> (match Env.find_value (tok ()) with
              | d                   -> box (none (VDef d))
              | exception Not_found -> raise Not_saved)
    | "k" -> let c = none (tok ()) in cons no_pos c (valu xs)
    | "r" ->
       let rec fn m n =
         if n = 0 then m else
           let l = tok () in
           let v = valu xs in
           fn (A.add l (no_pos, v) m) (n-1)
       in
       reco no_pos (fn A.empty (num ()))
    | "l" -> let (x,f) = bndr xs in labs no_pos NoLz None x f
    | "w" -> wit V
    | _   -> raise Not_saved
  in
  unbox (term [])

(** The result saved for a goal, if any. *)
let find_proof : proofs -> goal -> (term -> term) result option =
  fun ps g ->
    match Hashtbl.find ps.old_proofs g.key with
    | exception Not_found -> None
    | r                   ->
       Hashtbl.remove ps.old_proofs g.key;
       match r with
       | Failed(c,t) -> Some (Failed(c,t))
       | Proof(l,s)  ->
          match read_term g s (none (Valu (none Scis))) with
          | exception Not_saved -> None
          | _                   -> Some (Proof(l, read_term g s))

let add_proof : proofs -> goal -> (term -> term) result -> unit =
  fun ps g r ->
    let add r = ps.new_proofs <- (g.key,r) :: ps.new_proofs in
    match r with
    | Failed(c,t) -> add (Failed(c,t))
    | Proof(l,p)  ->
       let leaf = none (Valu (none Scis)) in
       try add (Proof(l, write_term g leaf (p leaf)))
       with Not_saved -> log_memo "proof not saved: %a" Print.ex (p leaf)

(** {6 Files} *)

type val_memo = memo_tbl * saved
type memo     = (string * val_memo) list
type memo2    = memo option * memo (*old memo/new memo*)

let write_memo : Buffer.t -> memo_tbl -> unit = fun b tbl ->
  let out s = Buffer.add_string b s; Buffer.add_char b ' ' in
  let rec fn tbl =
    out (match !(tbl.info) with NoInfo -> "-" | Weak -> "w" | OpDf -> "o");
    let list l =
      out (string_of_int (List.length l)); List.iter (fun (n,t) -> out n; fn t) l
    in
    match !(tbl.below) with
    | MNil        -> out "."
    | MApp(t1,t2) -> out "a"; fn t1; fn t2
    | MCas(m,ms)  -> out "c"; fn m; list ms
    | MRec(ms)    -> out "r"; list ms
    | MDf(m)      -> out "d"; fn m
  in
  fn tbl

let read_memo : string -> memo_tbl = fun s ->
  let tok = reader s in
  let rec fn () =
    let info = match tok () with "w" -> Weak | "o" -> OpDf | _ -> NoInfo in
    let list () =
      List.init (int_of_string (tok ())) (fun _ -> let n = tok () in (n, fn ()))
    in
    let below = match tok () with
      | "a" -> let t = fn () in MApp(t, fn ())
      | "c" -> let m = fn () in MCas(m, list ())
      | "r" -> MRec(list ())
      | "d" -> MDf(fn ())
      | _   -> MNil
    in
    { info = ref info; below = ref below }
  in
  fn ()

let header = "PML memo 1"

(** One line for each value, one for its applications and one for each proof. *)
let save_memo : string -> memo -> unit = fun fn memo ->
  let b = Buffer.create 4096 in
  let line fmt = Printf.bprintf b (fmt ^^ "\n") in
  let result = function
    | (k, Failed(c,t))    -> line "F %s %d %d" k c t
    | (k, Proof((c,t),s)) -> line "P %s %d %d %s" k c t s
  in
  let value (name, (tbl, proofs)) =
    line "V %s" name; write_memo b tbl; line ""; List.iter result proofs in
  line "%s" header; List.iter value memo;
  let same () =
    let ch = open_in_bin fn in
    Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
        in_channel_length ch = Buffer.length b
        && really_input_string ch (Buffer.length b) = Buffer.contents b)
  in
  if not (Sys.file_exists fn && same ()) then
    begin
      let ch = open_out_bin fn in
      Buffer.output_buffer ch b; close_out ch
    end

(** An empty memo is returned if the file can not be read. *)
let load_memo : string -> memo = fun fn ->
  let rec read ch acc =
    match input_line ch with
    | exception End_of_file -> List.rev_map (fun (n,(t,l)) -> (n,(t,List.rev l))) acc
    | s                     ->
       match s.[0], acc with
       | 'V', _                  ->
          let name = String.sub s 2 (String.length s - 2) in
          let tbl = read_memo (input_line ch) in
          read ch ((name, (tbl, [])) :: acc)
       | 'F', (n,(t,l)) :: acc ->
          let r = Scanf.sscanf s "F %s %d %d" (fun k c t -> (k, Failed(c,t))) in
          read ch ((n,(t,r::l)) :: acc)
       | 'P', (n,(t,l)) :: acc ->
          let fn k c t i =
            (k, Proof((c,t), String.sub s i (String.length s - i))) in
          let r = Scanf.sscanf s "P %s %d %d %n" fn in
          read ch ((n,(t,r::l)) :: acc)
       | _                       -> raise Not_saved
  in
  try
    let ch = open_in_bin fn in
    Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
        if input_line ch <> header then [] else read ch [])
  with Sys_error _ | End_of_file | Not_saved | Failure _ | Invalid_argument _
     | Scanf.Scan_failure _ -> []
