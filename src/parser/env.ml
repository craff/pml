open Sorts
open Ast
open Pos

type assoc = LeftAssoc | RightAssoc | NonAssoc
type infix = { name:string
             ; prio:float
             ; asso:assoc
             ; hiho:bool }

let infix_tbl : (string, infix) Hashtbl.t = Hashtbl.create 101

module SMap = Map.Make(String)

(** Definitions, with their names and their positions. *)
module DMap = Map.Make(struct type t = string * Flow.loc let compare = compare end)
type defs = { values : value DMap.t ; exprs : any_expr DMap.t }

let no_defs = { values = DMap.empty ; exprs = DMap.empty }
let union d1 d2 =
  let fn _ d _ = Some d in
  { values = DMap.union fn d1.values d2.values ; exprs = DMap.union fn d1.exprs d2.exprs }

(** What a ".pmi" contains. *)
type contents =
  { sorts  : any_sort SMap.t
  ; named  : any_expr SMap.t
  ; known  : value SMap.t
  ; defs   : defs
  ; others : defs   (** of the other files, without their contents *)
  ; flow   : Flow_data.data }

type env =
  { global_sorts  : any_sort SMap.t
  ; local_sorts   : any_sort SMap.t
  ; global_exprs  : any_expr SMap.t
  ; local_exprs   : any_expr SMap.t
  ; global_values : value SMap.t
  ; local_values  : value SMap.t
  ; local_infix   : infix SMap.t
  ; local_defs    : defs   (** also the ones that are hidden by another one *)
  ; other_defs    : defs   (** of all the files that are loaded *)
  ; loaded        : contents SMap.t }

let empty =
  { global_sorts  = SMap.empty
  ; local_sorts   = SMap.empty
  ; global_exprs  = SMap.empty
  ; local_exprs   = SMap.empty
  ; global_values = SMap.empty
  ; local_values  = SMap.empty
  ; local_infix  = SMap.empty
  ; local_defs   = no_defs
  ; other_defs   = no_defs
  ; loaded       = SMap.empty }

let env = ref empty

let find_sort : string -> any_sort =
  fun id -> SMap.find id !env.global_sorts

let find_expr : string -> any_expr =
  fun id -> SMap.find id !env.global_exprs

let find_value : string -> value =
  fun id -> SMap.find id !env.global_values

(** A value that was computed for another file contains the definitions of that file. This gives the ones that [open] and
    [close] change in the current file. *)
let current : value -> value = fun v ->
  let id = (v.value_name.elt, Flow.loc v.value_name.pos) in
  try DMap.find id !env.local_defs.values with Not_found ->
  try DMap.find id !env.other_defs.values with Not_found -> v

let add_sort : type a. string -> a sort -> unit =
  fun id s ->
    let global_sorts = SMap.add id (Sort s) !env.global_sorts in
    let local_sorts = SMap.add id (Sort s) !env.local_sorts in
    env := {!env with global_sorts; local_sorts}

let add_expr : type a. strloc -> a sort -> a ebox -> unit =
  fun expr_name s expr_box ->
    let expr_def = Bindlib.unbox expr_box in
    let expr_hash = Hash.hash_expr expr_def in
    let ex = Expr(s, {expr_name; expr_def; expr_hash}) in
    let defs = !env.local_defs in
    let local_defs = if not (has_pos expr_name.pos) then defs else
      { defs with exprs = DMap.add (expr_name.elt, Flow.loc expr_name.pos) ex defs.exprs } in
    let global_exprs = SMap.add expr_name.elt ex !env.global_exprs in
    let local_exprs = SMap.add expr_name.elt ex !env.local_exprs in
    env := {!env with global_exprs; local_exprs; local_defs}

let rec is_prop : p ex loc -> bool = fun a ->
  match (Norm.whnf a).elt with
  | HDef(_,a)     -> is_prop a.expr_def
  | DSum _        -> false
  | Mach _        -> false
  | Arra _        -> false
  | Prod(l,_)     -> l = A.empty
  | Univ(_,b)     -> let (_,t) = bndr_open b in
                     is_prop t
  | Exis(_,b)     -> let (_,t) = bndr_open b in
                     is_prop t
  | FixM(so,o,b,l)-> let t = unroll_FixM so o b l in
                     is_prop t
  | FixN(so,o,b,l)-> let t = unroll_FixN so o b l in
                     is_prop t
  | Memb(_,t)     -> is_prop t
  | Rest(t,_)     -> is_prop t
  | Impl(_,t)     -> is_prop t
  | Func(_,a,b,_,_) -> is_prop b
  | Vari(_)       -> false
  | HApp(_)       -> false
  | Goal(_)       -> false
  | ESch(_)       -> assert false
  | ITag(_)       -> assert false
  | EWit(_)       -> assert false
  | UWit(_)       -> assert false
  | UVar(_)       -> assert false
  | _             -> .


(* A value is computed only if it is needed, and only once for all the files that are checked. *)
let computed : (string * Flow.loc, e_valu * v ex loc * int) Hashtbl.t =
  Hashtbl.create 101

let compute : string * Flow.loc -> e_valu Lazy.t -> e_valu * v ex loc * int =
  fun id v ->
    try Hashtbl.find computed id with Not_found ->
      let v = Lazy.force v in
      let eras = Erase.to_valu v in
      let r = (v, eras, Hash.hash_expr eras) in
      Hashtbl.add computed id r; r

let add_value : strloc -> bool option -> term -> prop -> e_valu Lazy.t -> bool =
  fun value_name closed value_orig value_type value_eval ->
    let id = (value_name.elt, Flow.loc value_name.pos) in
    let all = lazy (compute id value_eval) in
    let value_eval = lazy (let (v,_,_) = Lazy.force all in v) in
    let value_eras = lazy (let (_,v,_) = Lazy.force all in v) in
    let value_hash = lazy (let (_,_,h) = Lazy.force all in h) in
    let closed = match closed with
      | None   -> is_prop value_type
      | Some c -> c
    in
    let value_clos = Timed.tref closed in
    let nv = { value_name; value_type; value_orig; value_clos
             ; value_eval; value_eras; value_hash}
    in
    let global_values = SMap.add value_name.elt nv !env.global_values in
    let local_values = SMap.add value_name.elt nv !env.local_values in
    let defs = !env.local_defs in
    let local_defs = if not (has_pos value_name.pos) then defs else
      { defs with values = DMap.add id nv defs.values } in
    env := {!env with global_values; local_values; local_defs};
    closed

let add_infix : string -> infix -> unit =
  fun sym infix ->
    let local_infix = SMap.add sym infix !env.local_infix in
    env := {!env with local_infix}

let parents = ref []

exception Compile

let same_contents : value -> value -> unit = fun v w ->
  v.value_orig <- w.value_orig; v.value_type <- w.value_type; v.value_eval <- w.value_eval;
  v.value_eras <- w.value_eras; v.value_hash <- w.value_hash; v.value_clos <- w.value_clos

let output_value ch v = Marshal.(to_channel ch v [Closures])
let input_value ch =
  try Marshal.from_channel ch
  (* NOTE End_of_file should happen only when pml is interrupted *)
  (* while saving. *)
  with Failure _ | End_of_file -> raise Compile

(** Call [f] when the contents of these definitions are removed. *)
let without_contents : defs -> (unit -> unit) -> unit = fun defs f ->
  let scis = none (Scis : v ex) in
  let term = none (Valu scis) and prop = none (Goal(P, "", NoCB)) in
  let (eval, eras, hash) = (Lazy.from_val VScis, Lazy.from_val scis, Lazy.from_val 0) in
  let clos = Timed.tref false in
  let value _ v l =
    let old = { v with value_orig = v.value_orig } in
    v.value_orig <- term; v.value_type <- prop; v.value_eval <- eval; v.value_eras <- eras;
    v.value_hash <- hash; v.value_clos <- clos;
    (fun () -> same_contents v old) :: l
  in
  let expr _ (Expr(s,e)) l =
    let old = e.expr_def in
    e.expr_def <- none (Goal(s, "", NoCB));
    (fun () -> e.expr_def <- old) :: l
  in
  let restore = DMap.fold value defs.values (DMap.fold expr defs.exprs []) in
  Fun.protect ~finally:(fun () -> List.iter (fun f -> f ()) restore) f

(** Put back the contents of the definitions of [defs] that come from other files. *)
let with_contents : defs -> defs -> unit = fun others defs ->
  DMap.iter (fun id v -> same_contents v (DMap.find id others.values)) defs.values;
  DMap.iter (fun id (Expr(s,e)) ->
    let Expr(s',e') = DMap.find id others.exprs in
    match eq_sort s s' with
    | Eq.Eq  -> e.expr_def <- e'.expr_def
    | Eq.NEq -> assert false) defs.exprs

let save_file : string -> unit = fun fn ->
  let cfn = Filename.chop_suffix fn ".pml" ^ ".pmi" in
  let ch = open_out cfn in
  let deps =
    match !parents with
    | []   -> assert false
    | _::l -> let deps = List.concat (List.map (!) !parents) in
              parents := l; List.sort_uniq String.compare deps
  in
  (* make sure load_infix sees a closure too, to recompile
     soon enough *)
  output_value ch (fun _ -> ());
  output_value ch (deps:string list);
  output_value ch !env.local_infix;
  let e = !env in
  without_contents e.other_defs (fun () ->
    output_value ch { sorts = e.local_sorts; named = e.local_exprs; known = e.local_values
                    ; defs = e.local_defs; others = e.other_defs; flow = Flow_data.current () });
  close_out ch

(* Obtain the modification time of a file as a float (neg_infinity is return
   when the file does not exist. *)
let mod_time : string -> float = fun fname ->
  if Sys.file_exists fname then Unix.((stat fname).st_mtime)
  else neg_infinity

(* Test if a file is more recent than another file (or the binary). *)
let more_recent source target =
  mod_time source > mod_time target

(** The current file depends on this test of the system. *)
let add_test name = match !parents with
  | []     -> ()
  | dep::_ -> dep := System.test name :: !dep

let start fn =
  parents := ref [] :: !parents

let find_file : string -> string = fun fn ->
  let add_fn dir = Filename.concat dir fn in
  let ls = fn :: (List.map add_fn Config.path) in
  let rec find ls =
    match ls with
    | []     -> Output.err_msg "File \"%s\" does not exist." fn; exit 1
    | fn::ls -> if Sys.file_exists fn then fn else find ls
  in find ls

let find_module : string list -> string = fun ps ->
  let fn = (String.concat "/" ps) ^ ".pml" in
  find_file fn

let check_deps deps cfn ch =
  let (tests, deps) = List.partition (fun d -> d.[0] = '#') deps in
  if List.exists System.has_changed tests || List.exists (fun source ->
         let source = find_file source in
         let dfn = Filename.chop_suffix source ".pml" ^ ".pmi" in
         more_recent source cfn ||
           not (Sys.file_exists dfn) ||
             more_recent dfn cfn) deps
  then
    begin
      close_in ch;
      raise Compile;
    end

let load_infix : string -> unit = fun fn ->
  let cfn = Filename.chop_suffix fn ".pml" ^ ".pmi" in
  if more_recent fn cfn then raise Compile
  else
    let ch = open_in cfn in
    let _ = input_value ch in
    let (deps:string list) = input_value ch in
    check_deps deps cfn ch;
    let infix = input_value ch in
    SMap.iter (Hashtbl.replace infix_tbl) infix;
    close_in ch

(** Read these files. The definitions that they take from other files are in the same list, or already
    loaded. *)
let read_files : string list -> unit = fun fns ->
  let read fn =
    let ch = open_in (Filename.chop_suffix fn ".pml" ^ ".pmi") in
    let _ = input_value ch in
    let (_:string list) = input_value ch in
    let _infix = input_value ch in
    let (c : contents) = input_value ch in
    close_in ch;
    Flow_data.load fn c.flow; (fn, c)
  in
  let files = List.map read (List.filter (fun fn -> fn.[0] <> '#' && not (SMap.mem fn !env.loaded)) fns) in
  let other_defs = List.fold_left (fun ds (_,c) -> union c.defs ds) !env.other_defs files in
  List.iter (fun (_,c) -> with_contents other_defs c.others) files;
  let loaded = List.fold_left (fun m (fn,c) -> SMap.add fn c m) !env.loaded files in
  env := { !env with other_defs; loaded }

let load_file : string -> unit = fun fn ->
  let cfn = Filename.chop_suffix fn ".pml" ^ ".pmi" in
  begin
    match !parents with
    | [] -> ()
    | dep::_ -> dep := fn :: !dep
  end;
  if more_recent fn cfn then
    raise Compile
  else
    let ch = open_in cfn in
    let _ = input_value ch in
    let (deps:string list) = input_value ch in
    check_deps deps cfn ch;
    close_in ch;
    let deps = List.map (fun d -> if d.[0] = '#' then d else find_file d) deps in
    begin
      match !parents with
      | [] -> ()
      | dep::_ -> dep := deps @ !dep
    end;
    read_files (List.sort_uniq compare (fn :: deps));
    let c = SMap.find fn !env.loaded in
    let global_sorts  = SMap.fold SMap.add c.sorts !env.global_sorts  in
    let global_exprs  = SMap.fold SMap.add c.named !env.global_exprs  in
    let global_values = SMap.fold SMap.add c.known !env.global_values in
    env := { !env with global_sorts; global_exprs; global_values }

exception Unknown_constructors of string list
exception Unknown_fields of string list

let names m = List.sort compare (A.fold (fun c _ l -> c :: l) m [])

(* The sets of names of a type: its constructors, or the fields of a closed record, which may be the argument
   of a constructor. *)
let sets : type a. bool -> a ex loc -> string list list = fun fields e ->
  let rec fn : type a. a ex loc -> string list list = fun e -> match (Norm.whnf e).elt with
    | HFun(_,_,b)            -> fn (bndr_term b)
    | FixM(_,_,b,_)          -> fn (bndr_term b)
    | FixN(_,_,b,_)          -> fn (bndr_term b)
    | HDef(_,d)              -> fn d.expr_def
    | Exis(_,b)              -> fn (bndr_term b)
    | Rest(a,_)              -> fn a
    | Memb(_,a)              -> (match (Norm.whnf a).elt with Prod(m,_) when fields -> [names m] | _ -> fn a)
    | DSum(m,_) when fields  -> A.fold (fun _ (_,a) l -> (match (Norm.whnf a).elt with HDef _ -> [] | _ -> fn a) @ l) m []
    | DSum(m,_)              -> [names m]
    | _                      -> []
  in fn e

(* The only set that contains [known], in the types that are defined. *)
let only_one : bool -> string option -> string list -> string list option = fun fields name known ->
  let add id (Expr(_,d)) l =
    if name <> None && name <> Some id then l else
    let is_good cs = List.for_all (fun c -> List.mem c cs) known in
    List.fold_left (fun l cs -> if is_good cs && not (List.mem cs l) then cs :: l else l) l (sets fields d.expr_def)
  in
  match SMap.fold add !env.global_exprs [] with [cs] -> Some cs | _ -> None

(** All the constructors of the type that has these ones, if there is only one. *)
let constructors : string list -> string list = fun known ->
  match only_one false None known with Some cs -> cs | None -> raise (Unknown_constructors known)

(** All the fields of the records that have these ones. The type may be given. *)
let fields : string option -> string list -> string list = fun name known ->
  match only_one true name known with Some ls -> ls | None -> raise (Unknown_fields known)
