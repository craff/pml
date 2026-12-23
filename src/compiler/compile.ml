(** Compilation to C. Every value is a word. The flow graph gives the live code,
    the positions of the fields and the functions that an application may call. *)

open Extra
open Bindlib
open Ast

(** Name of the executable, or of the C file, when compiling. *)
let output : string option ref = ref None

(** True for the file given on the command line, when compiling. *)
let is_root () = !output <> None && match !Env.parents with
  | [_] -> true
  | _   -> false

(** Definitions of the root file, last first. *)
let roots : value list ref = ref []

(** {5 Intermediate language} *)

type var =
  { id            : int
  ; name          : string
  ; mutable const : string option (** C expression, if it is a constant *) }

type valu =
  | Var  of var
  | Glob of glob
  | Lam  of lam
  | Con  of Flow.t * int * valu option
  | Rec  of Flow.t * (int * valu) list (** live fields with their positions *)
  | Unit                               (** or dead value *)

and lam =
  { node        : Flow.t
  ; arg         : var
  ; body        : term
  ; laz         : bool
  ; mutable fun_name : string (** name of its definition *)
  ; mutable fvs : var list option }

and term =
  | Valu  of valu
  | Appl  of term * (Flow.t * term) list (** first argument first *)
  | Let   of var * term * term
  | Fix   of var * valu
  | Save  of lam
  | Rest  of var * term
  | Delm  of lam
  | Proj  of Flow.t * valu * string
  | Case  of Flow.t * valu * (string * var * term) list
  | Prnt  of string
  | Fail  of string

and glob =
  { gname          : string
  ; gfile          : string
  ; gpos           : int
  ; gterm          : term
  ; mutable gconst : string option }

let new_id = let c = ref 0 in fun () -> incr c; !c

let ascii s =
  let fn c = match c with 'a'..'z' | 'A'..'Z' | '0'..'9' -> c | _ -> '_' in
  String.map fn s

let new_var name = { id = new_id (); name; const = None }
let vname x = Printf.sprintf "%s_%d" (ascii x.name) x.id

let lam fun_name node arg body =
  { node; arg; body; laz = false; fun_name; fvs = None }

(** {5 Translation} *)

type info =
  { live   : Live.t
  ; layout : Layout.t
  ; users  : Flow.t -> Flow.t list
  ; terms  : value -> e_term
  ; globs  : (string * Flow.loc, glob) Hashtbl.t
  ; defs   : glob list ref (** definitions used by the program *)
  ; file   : string ref    (** file of the current definition *)
  ; name   : string ref    (** name of the current definition *)
  ; deps   : (string, string) Hashtbl.t (** files used by a file *)
  ; lams   : (Flow.t, lam) Hashtbl.t (** functions that are not in a redex *)
  ; apps   : (Flow.t, int) Hashtbl.t (** number of successive applications *)
  ; cons   : (Flow.t, valu option) Hashtbl.t (** arguments of constructors *) }

let alive info k p =
  try Hashtbl.find info.live.parts (k,p) with Not_found -> false

let index info c = try Layout.M.find c info.layout.constrs with Not_found -> 0

let rec valu info env v : valu = match v with
  | VVari(x)     -> Var(List.assoc (uid_of x) env)
  | VVdef(d)     ->
     let g = glob info d in
     let f = !(info.file) in
     if f <> g.gfile && not (List.mem g.gfile (Hashtbl.find_all info.deps f)) then
       Hashtbl.add info.deps f g.gfile;
     Glob g
  | VScis        -> Unit
  | VLAbs(k,b)   ->
     if alive info k "body" then add_lam info (func info env k b) else Unit
  | VLazy(k,r)   ->
     begin
       match !r with
       | Frz t when alive info k "body" ->
          let l = lam !(info.name) k (new_var "_") (term info env t) in
          add_lam info { l with laz = true }
       | _ -> Unit
     end
  | VCons(k,c,v) ->
     let arg = if alive info k c then Some (valu info env v) else None in
     Hashtbl.add info.cons k arg;
     Con(k, index info c, arg)
  | VReco(k,m)   ->
     let fn l v fs =
       if alive info k l then
         (Layout.field info.layout k l, valu info env v) :: fs
       else fs
     in
     match A.fold fn m [] with
     | [] -> Unit
     | fs -> Rec(k,fs)

and add_lam info l = Hashtbl.add info.lams l.node l; Lam l

and func info env k b =
  let (x, t) = unbind b in
  let y = new_var (name_of x) in
  lam !(info.name) k y (term info ((uid_of x, y) :: env) t)

and term info env t : term = match t with
  | TVari(x)      -> Valu(Var(List.assoc (uid_of x) env))
  | TValu(v)      -> Valu(valu info env v)
  | TAppl _
  | TFrce _       -> appl info env [] t
  | TFixY(b)      ->
     let (x, v) = unbind b in
     let y = new_var (name_of x) in
     let v = valu info ((uid_of x, y) :: env) v in
     (match v with Lam l -> l.fun_name <- y.name | _ -> ());
     Fix(y, v)
  | TMAbs(b)      ->
     let (x, t) = unbind b in
     let y = new_var (name_of x) in
     Save(lam "save" Flow.Non y (term info ((uid_of x, y) :: env) t))
  | TName(s,t)    ->
     begin
       match s with
       | SVari(x) -> Rest(List.assoc (uid_of x) env, term info env t)
       | _        -> assert false
     end
  | TDelm(t)      -> Delm(lam "delim" Flow.Non (new_var "_") (term info env t))
  | TProj(k,v,l)  -> Proj(k, valu info env v, l)
  | TCase(k,v,m)  ->
     let v = valu info env v in
     let fn c b l =
       if alive info k c then
         let (x, t) = unbind b in
         let y = new_var (name_of x) in
         (c, y, term info ((uid_of x, y) :: env) t) :: l
       else l
     in
     Case(k, v, A.fold fn m [])
  | TPrnt(s)      -> Prnt s
  | TClck(_)      -> Fail "the clock is not implemented"

(* The arguments are evaluated from right to left, then the function. *)
and appl info env args t = match t with
  | TAppl(k,t,u) -> appl info env ((k, term info env u) :: args) t
  | TFrce(k,t)   -> appl info env ((k, Valu Unit) :: args) t
  | _            ->
     let rec redex env lets args t = match (t, args) with
       | (TValu(VLAbs(_,b)), (_,u)::args) ->
          let (x, t) = unbind b in
          let y = new_var (name_of x) in
          redex ((uid_of x, y) :: env) ((y,u) :: lets) args t
       | _                                ->
          let n = List.length args in
          List.iteri (fun i (k,_) -> Hashtbl.add info.apps k (n - i)) args;
          let t = term info env t in
          (* the last argument is evaluated first *)
          let t = List.fold_left (fun t (y,u) -> Let(y,u,t)) t (List.rev lets) in
          if args = [] then t else Appl(t, args)
     in
     redex env [] args t

and glob info d =
  let (name, (gfile, gpos, _)) as id = Live.value_id d in
  try Hashtbl.find info.globs id with Not_found ->
    let (file, def) = (!(info.file), !(info.name)) in
    info.file := gfile; info.name := name;
    let gterm = term info [] (info.terms d) in
    info.file := file; info.name := def;
    let gname = Printf.sprintf "%s_%d" (ascii name) (new_id ()) in
    let g = { gname; gfile; gpos; gterm; gconst = None } in
    Hashtbl.add info.globs id g;
    info.defs := g :: !(info.defs); g

(** The files with their definitions, after the files that they use. *)
let files : info -> (string * glob list) list = fun info ->
  let res = ref [] in
  let rec add f =
    if not (List.mem_assoc f !res) then
      begin
        List.iter add (Hashtbl.find_all info.deps f);
        let defs = List.filter (fun g -> g.gfile = f) !(info.defs) in
        let defs = List.sort (fun g h -> compare g.gpos h.gpos) defs in
        res := (f, defs) :: !res
      end
  in
  List.iter (fun g -> add g.gfile) !(info.defs);
  List.rev !res

(** {5 Free variables, constants excluded} *)

let rec fvs_valu v acc = match v with
  | Var x        -> if x.const <> None || List.memq x acc then acc else x :: acc
  | Lam l        -> fvs_lam l acc
  | Con(_,_,Some v) -> fvs_valu v acc
  | Rec(_,fs)    -> List.fold_left (fun acc (_,v) -> fvs_valu v acc) acc fs
  | Con(_,_,None)
  | Glob _
  | Unit         -> acc

(* The result is kept, and the variables that became constants are removed. *)
and fvs_lam l acc =
  let xs = match l.fvs with
    | Some xs -> xs
    | None    -> let xs = remove [l.arg] (fvs_term l.body []) in
                 l.fvs <- Some xs; xs
  in
  List.fold_left (fun acc x -> fvs_valu (Var x) acc) acc xs

and remove ys xs = List.filter (fun x -> not (List.memq x ys)) xs

and under ys f acc =
  List.fold_left (fun acc x -> fvs_valu (Var x) acc) acc (remove ys (f []))

and fvs_term t acc = match t with
  | Valu v        -> fvs_valu v acc
  | Appl(t,l)     ->
     List.fold_left (fun acc (_,u) -> fvs_term u acc) (fvs_term t acc) l
  | Let(x,t,u)    -> fvs_term t (under [x] (fvs_term u) acc)
  | Fix(x,v)      -> under [x] (fvs_valu v) acc
  | Save l
  | Delm l        -> fvs_lam l acc
  | Rest(x,t)     -> fvs_valu (Var x) (fvs_term t acc)
  | Proj(_,v,_)   -> fvs_valu v acc
  | Case(_,v,bs)  ->
     let fn acc (_,x,t) = under [x] (fvs_term t) acc in
     List.fold_left fn (fvs_valu v acc) bs
  | Prnt _
  | Fail _        -> acc

let closed l = fvs_lam l [] = []

(** {5 Constants} *)

let code_name l = Printf.sprintf "%s_%d" (ascii l.fun_name) l.arg.id
let clos_name l = code_name l ^ "_clos"
let clos_expr l = Printf.sprintf "(val)%s" (clos_name l)
let glob_expr g = match g.gconst with
  | Some c -> c
  | None   -> Printf.sprintf "%s.%s" (ascii g.gfile) g.gname

(** C expression for the values that are known before the execution. *)
let constant : valu -> string option = fun v -> match v with
  | Var x           -> x.const
  | Glob g          -> Some (glob_expr g)
  | Lam l           -> if closed l then Some (clos_expr l) else None
  | Con(_,n,None)   -> Some (Printf.sprintf "ATOM(%d)" n)
  | Unit            -> Some "(val)0"
  | Con(_,_,Some _)
  | Rec _           -> None

(** Find the variables which are constants. The outer binders come first. *)
let rec find_const : term -> string option = fun t -> match t with
  | Valu v      -> let c = constant v in find_const_valu v; c
  | Fix(x,v)    ->
     begin
       match v with
       | Lam l when remove [x] (fvs_lam l []) = [] -> x.const <- Some (clos_expr l)
       | _                                         -> ()
     end;
     find_const_valu v; x.const
  | Let(x,t,u)  -> x.const <- find_const t; ignore (find_const u); None
  | Appl(t,l)   ->
     ignore (find_const t);
     List.iter (fun (_,u) -> ignore (find_const u)) l; None
  | Save l
  | Delm l      -> find_const_valu (Lam l); None
  | Rest(_,t)   -> ignore (find_const t); None
  | Proj(_,v,_) -> find_const_valu v; None
  | Case(_,v,l) ->
     find_const_valu v;
     List.iter (fun (_,_,t) -> ignore (find_const t)) l; None
  | Prnt _
  | Fail _      -> None

and find_const_valu v = match v with
  | Lam l         -> ignore (find_const l.body)
  | Con(_,_,Some v) -> find_const_valu v
  | Rec(_,fs)     -> List.iter (fun (_,v) -> find_const_valu v) fs
  | Var _
  | Glob _
  | Con(_,_,None)
  | Unit          -> ()

(** {5 Arity of functions} *)

(** Number of successive abstractions. *)
let rec depth l = match l.body with
  | Valu(Lam l') when not l.laz && not l'.laz -> 1 + depth l'
  | _                                         -> 1

type calls =
  { arity : Flow.t -> int       (** number of arguments taken together *)
  ; known : Flow.t -> lam option (** the function, if there is only one *) }

(** Representative of the connected component of a node. *)
let components : (Flow.t * Flow.t) list -> Flow.t -> Flow.t = fun links ->
  let parent = Hashtbl.create 1001 in
  let rec repr k = match Hashtbl.find_opt parent k with
    | None   -> k
    | Some p -> let r = repr p in Hashtbl.replace parent k r; r
  in
  let fn (k,a) =
    let (p, q) = (repr k, repr a) in
    if p <> q then Hashtbl.replace parent p q
  in
  List.iter fn links; repr

let nodes tbl = List.sort_uniq compare (List.of_seq (Hashtbl.to_seq_keys tbl))

(** Functions that may be used by the same application must take the same number
    of arguments, and all the applications must give them: this is the minimum
    for each connected component of the graph. *)
let calls : info -> calls = fun info ->
  let funs = Hashtbl.create 1001 in
  let fn k =
    let us = List.filter (Hashtbl.mem info.apps) (info.users k) in
    List.map (fun a -> Hashtbl.add funs a k; (k,a)) us
  in
  let repr = components (List.concat_map fn (nodes info.lams)) in
  let mins = Hashtbl.create 1001 in
  let add k n =
    let k = repr k in
    match Hashtbl.find_opt mins k with
    | Some m when m <= n -> ()
    | _                  -> Hashtbl.replace mins k n
  in
  Hashtbl.iter (fun k l -> add k (depth l)) info.lams;
  Hashtbl.iter add info.apps;
  let known a = match Hashtbl.find_all funs a with
    | [k] -> (match Hashtbl.find_all info.lams k with [l] -> Some l | _ -> None)
    | _   -> None
  in
  { arity = (fun k -> Hashtbl.find mins (repr k)); known }

(** {5 Representation of constructors} *)

(** Constructors with or without argument, in a case analysis. *)
type shape = Atoms | Blocks | Both

type constrs =
  { shape  : Flow.t -> string -> shape
  (** constructors that may reach a case *)
  ; tagged : Flow.t -> bool
  (** do the blocks contain the index of the constructor ? *)
  ; merged : Flow.t -> string -> bool
  (** is the argument a record written in the block of the constructor ? *) }

let constrs : info -> constrs = fun info ->
  let cases k =
    List.filter (function Flow.Cas _ -> true | _ -> false) (info.users k)
  in
  let name = function Flow.Con(_,c) -> c | _ -> assert false in
  let cons = List.filter (function Flow.Con _ -> true | _ -> false)
               (nodes info.cons) in
  let repr = components
               (List.concat_map (fun k -> List.map (fun u -> (k,u)) (cases k)) cons) in
  let shapes = Hashtbl.create 101 in
  let split = Hashtbl.create 101 in
  let fn k =
    let args = Hashtbl.find_all info.cons k in
    let add u arg =
      let s = if arg = None then Atoms else Blocks in
      match Hashtbl.find_opt shapes (u, name k) with
      | None              -> Hashtbl.add shapes (u, name k) s
      | Some r when r = s -> ()
      | Some _            -> Hashtbl.replace shapes (u, name k) Both
    in
    List.iter (fun u -> List.iter (add u) args) (cases k);
    let mergeable arg = match arg with
      | Some(Rec _) | None -> true
      | Some _             -> false
    in
    if not (List.for_all mergeable args) then
      Hashtbl.replace split (repr k, name k) ()
  in
  List.iter fn cons;
  let blocks = Hashtbl.create 101 in
  let tags = Hashtbl.create 101 in
  let fn (u,_) s =
    if s = Both || (s = Blocks && Hashtbl.mem blocks u) then
      Hashtbl.replace tags (repr u) ();
    if s = Blocks then Hashtbl.replace blocks u ()
  in
  Hashtbl.iter fn shapes;
  { shape  = (fun u c -> try Hashtbl.find shapes (u,c) with Not_found -> Both)
  ; tagged = (fun k -> Hashtbl.mem tags (repr k))
  ; merged = (fun k c -> not (Hashtbl.mem split (repr k, c))) }

(** Has a record, or the record read by a projection, a header with its size and
    the index of its constructor ? This is the same for all the records that may
    be used by the same projection. *)
let headers : info -> constrs -> Flow.t -> bool = fun info constrs ->
  let projs k =
    List.filter (function Flow.Prj _ -> true | _ -> false) (info.users k)
  in
  let recs = nodes info.layout.sizes in
  let repr = components
               (List.concat_map (fun k -> List.map (fun u -> (k,u)) (projs k)) recs) in
  let tbl = Hashtbl.create 101 in
  let add k = Hashtbl.replace tbl (repr k) () in
  (* the position of a field depends on the size *)
  let dyn u = Hashtbl.find_opt info.layout.projs u = Some None in
  List.iter (fun k -> if List.exists dyn (projs k) then add k) recs;
  let fn k arg = match (k, arg) with
    | (Flow.Con(_,c), Some(Rec(r,_))) ->
       if constrs.tagged k && constrs.merged k c then add r
    | _                               -> ()
  in
  Hashtbl.iter fn info.cons;
  fun k -> Hashtbl.mem tbl (repr k)

(** {5 Production of C} *)

let quote s =
  let b = Buffer.create 100 in
  let fn c = match c with
    | ' ' | '!' | '#'..'>' | '@'..'[' | ']'..'~' -> Buffer.add_char b c
    | _ -> Buffer.add_string b (Printf.sprintf "\\%03o" (Char.code c))
  in
  String.iter fn s; "\"" ^ Buffer.contents b ^ "\""

(** Position in the source: file, and line with column. *)
let position : Flow.loc -> string * string =
  let files = Hashtbl.create 11 in
  let read fn =
    try Hashtbl.find files fn with Not_found ->
      let txt = try
          let ch = open_in_bin fn in
          let txt = really_input_string ch (in_channel_length ch) in
          close_in ch; txt
        with Sys_error _ -> ""
      in
      Hashtbl.add files fn txt; txt
  in
  fun (fn, pos, _) ->
    let (line, col) = (ref 1, ref 0) in
    let count i c =
      if i < pos then
        if c = '\n' then (incr line; col := 0)
        else if Char.code c land 0xC0 <> 0x80 then incr col
    in
    String.iteri count (read fn);
    (fn, Printf.sprintf "%d:%d" !line !col)

(** Print lines of C with an indentation. *)
let indent : out_channel -> Buffer.t -> unit = fun ch b ->
  let depth = ref 0 in
  let fn l =
    let n = String.length l in
    if n > 0 && l.[0] = '}' then decr depth;
    if n > 0 then output_string ch (String.make (2 * !depth) ' ');
    output_string ch l; output_char ch '\n';
    if n > 0 && (l.[n-1] = '{' || (l.[n-1] = '/' && String.contains l '{' && l.[n-2] = '*'
                                        && not (String.contains l ';'))) then
      incr depth
  in
  List.iter fn (String.split_on_char '\n' (Buffer.contents b))

(** Variables that are used. *)
let used_vars : (string * glob list) list -> var -> bool = fun files ->
  let tbl = Hashtbl.create 1001 in
  let rec valu v = match v with
    | Var x           -> Hashtbl.replace tbl x.id ()
    | Lam l           -> term l.body
    | Con(_,_,Some v) -> valu v
    | Rec(_,fs)       -> List.iter (fun (_,v) -> valu v) fs
    | Con(_,_,None)
    | Glob _
    | Unit            -> ()
  and term t = match t with
    | Valu v
    | Fix(_,v)
    | Proj(_,v,_)     -> valu v
    | Appl(t,l)       -> term t; List.iter (fun (_,u) -> term u) l
    | Let(_,t,u)      -> term t; term u
    | Save l
    | Delm l          -> term l.body
    | Rest(x,t)       -> valu (Var x); term t
    | Case(_,v,l)     -> valu v; List.iter (fun (_,_,t) -> term t) l
    | Prnt _
    | Fail _          -> ()
  in
  List.iter (fun (_,defs) -> List.iter (fun g -> term g.gterm) defs) files;
  fun x -> Hashtbl.mem tbl x.id

(** Where to put the result of a term. *)
type dest = Return | Assign of string | Ignore

let to_c : info -> out_channel -> unit = fun info ch ->
  let files = files info in
  List.iter (fun (_,defs) ->
    List.iter (fun g -> g.gconst <- find_const g.gterm) defs) files;
  let used = used_vars files in
  let { arity; known } = calls info in
  let decls = Buffer.create 10000 in
  let codes = Buffer.create 10000 in
  let structs = Buffer.create 1000 in
  let max_size = ref 2 in
  let alloc n = max_size := max n !max_size; Printf.sprintf "alloc(%d)" n in
  let temp () = Printf.sprintf "t_%d" (new_id ()) in
  let constrs = constrs info in
  let headed = headers info constrs in
  let file = ref "" in
  (* Comment with the position of a node. *)
  let at k = match k with
    | Flow.(Lam l | App(l,_) | Rec l | Prj(l,_) | Con(l,_) | Cas l) ->
       let (n,_,_) = l in
       if n = "" then "" else
         let (fn, pos) = position l in
         if fn = !file then Printf.sprintf " /* %s */" pos
         else Printf.sprintf " /* %s:%s */" fn pos
    | _ -> ""
  in
  (* functions already translated, and constant closures that are used *)
  let done_ = Hashtbl.create 101 in
  let closures = Hashtbl.create 101 in
  let const c = Hashtbl.replace closures c (); c in
  let params n = String.concat ", " (List.init n (fun _ -> "val")) in
  let pr = Printf.bprintf in
  (* The result [e] of a term has no effect, except if it is a call. *)
  let ret ?(call=false) ?(pos="") b dest e = match dest with
    | Return   -> pr b "return %s;%s\n" e pos
    | Assign x -> pr b "%s = %s;%s\n" x e pos
    | Ignore   -> if call then pr b "%s;%s\n" e pos
  in
  let atomic e =
    let fn c = match c with
      | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true
      | _                                    -> false
    in
    List.for_all fn (List.of_seq (String.to_seq e))
  in
  let name b e =
    if atomic e then e else let x = temp () in pr b "val %s = %s;\n" x e; x
  in
  (* Expression for a value. The blocks are allocated first, in the variable
     [into] if it is given. *)
  let rec valu ?into b v = match v with
    | Var x           -> (match x.const with Some c -> const c | None -> vname x)
    | Glob g          -> const (glob_expr g)
    | Unit            -> "UNIT"
    | Con(_,n,None)   -> Printf.sprintf "ATOM(%d)" n
    | Con(k,n,Some v) ->
       let start = if constrs.tagged k then 1 else 0 in
       let c = match k with Flow.Con(_,c) -> c | _ -> assert false in
       let (start, size, fs) = match v with
         | Rec(r,fs) when constrs.merged k c ->
            let start = if headed r then 1 else 0 in
            (start, Hashtbl.find info.layout.sizes r, fs)
         | _                                 -> (start, 1, [(0,v)])
       in
       block ?into b (at k) (start + size) (header start n size) start fs
    | Rec(k,fs)       ->
       let size = Hashtbl.find info.layout.sizes k in
       let start = if headed k then 1 else 0 in
       block ?into b (at k) (start + size) (header start 0 size) start fs
    | Lam l           -> closure ?into b (arity l.node) l

  (* The values are computed before the allocation, except if they may use it. *)
  and block ?into b pos size words start fs =
    let e = Printf.sprintf "%s;%s" (alloc size) pos in
    let write x (i,e) = pr b "%s[%d] = %s;\n" x i e in
    match into with
    | Some x ->
       pr b "%s = %s\n" x e;
       let x' = Printf.sprintf "F(%s)" x in
       List.iter (write x') words;
       List.iter (fun (i,v) -> let e = valu b v in write x' (start+i, e)) fs; x
    | None   ->
       let fs = List.map (fun (i,v) -> let e = valu b v in (start+i, e)) fs in
       let x = temp () in
       pr b "val *%s = %s\n" x e;
       List.iter (write x) (words @ fs); x

  and header start index size =
    if start = 0 then [] else [(0, Printf.sprintf "HEADER(%d, %d)" index size)]

  and closure ?into b n l =
    code n l;
    if closed l then const (clos_expr l) else
      begin
        let slots = if l.laz then [(1, "UNIT"); (2, "UNIT")] else [] in
        let start = 1 + List.length slots in
        let fvs = List.mapi (fun i y -> (i, Var y)) (fvs_lam l []) in
        let words = (0, Printf.sprintf "(val)%s" (code_name l)) :: slots in
        block ?into b (at l.node) (start + List.length fvs) words start fvs
      end

  (* C function for a function with [n] arguments. The last argument is the
     closure, if it is needed. *)
  and code n l =
    if not (Hashtbl.mem done_ l.arg.id) then
      begin
        Hashtbl.add done_ l.arg.id (n, l);
        let rec args n l acc = match (n, l.body) with
          | (1, t)            -> (List.rev (l.arg::acc), t)
          | (_, Valu(Lam l')) -> args (n-1) l' (l.arg::acc)
          | _                 -> assert false
        in
        let (xs, t) = args n l [] in
        let names = List.map vname xs @ if direct l then [] else ["env"] in
        let args = String.concat ", " (List.map ((^) "val ") names) in
        pr decls "static val %s(%s);\n" (code_name l) (params (List.length names));
        let b = Buffer.create 1000 in
        let save = !file in
        begin
          match l.node with
          | Flow.Lam p when p <> ("",0,0) ->
             let (fn, pos) = position p in
             pr b "/* %s, %s:%s */\n" l.fun_name fn pos;
             file := fn
          | _                             -> pr b "/* %s */\n" l.fun_name
        end;
        pr b "static val %s(%s) {\n" (code_name l) args;
        let start = if l.laz then 3 else 1 in
        let fn i y = pr b "val %s = F(env)[%d];\n" (vname y) (i+start) in
        List.iteri fn (fvs_lam l []);
        if l.laz then
          begin
            pr b "if (F(env)[1]) return F(env)[2];\nval r;\n";
            term b (Assign "r") t;
            pr b "F(env)[2] = r;\nF(env)[1] = ATOM(1);\nreturn r;\n"
          end
        else term b Return t;
        pr b "}\n\n";
        file := save;
        Buffer.add_buffer codes b
      end

  (* Is the closure useless for a direct call ? *)
  and direct l = not l.laz && closed l

  (* Expression for the value of a term. *)
  and expr b t = match t with
    | Valu v       -> valu b v
    | Fix(x,v)     -> fix b x v
    | Proj(k,v,l)  -> proj b k v l
    | _            -> let x = temp () in bind b x t; x

  (* Definition of the C variable [x]. *)
  and bind b x t = match t with
    | Valu _
    | Fix _
    | Proj _       -> let e = expr b t in pr b "val %s = %s;\n" x e
    | Appl(t,args) ->
       let e = apply b t args in
       pr b "val %s = %s;%s\n" x e (at_args args)
    | Let(y,t,u)   -> let_ b y t; bind b x u
    | Save _
    | Delm _
    | Rest _
    | Case _
    | Prnt _
    | Fail _       -> pr b "val %s;\n" x; term b (Assign x) t

  and at_args args = at (fst (List.nth args (List.length args - 1)))

  and let_ b x t =
    if x.const <> None then constant t
    else if used x then bind b (vname x) t
    else term b Ignore t

  (* The value of a constant is already known, but not the code of functions. *)
  and constant t = match t with
    | Valu(Lam l)
    | Fix(_,Lam l) -> code (arity l.node) l
    | _            -> ()

  and proj b k v l =
    let e = valu b v in
    let start = if headed k then 1 else 0 in
    match Hashtbl.find_opt info.layout.projs k with
    | Some (Some p) -> Printf.sprintf "F(%s)[%d]" e (start + p)
    | Some None     ->
       let i = Layout.M.find l info.layout.labels in
       Printf.sprintf "FIELD(%s, %d)" (name b e) i
    | None          -> fail b "unknown record"; "UNIT"

  and apply b t args =
    let args = List.rev_map (fun (k,u) -> (k, expr b u)) (List.rev args) in
    let rec fn (h : unit -> string) t args = match args with
      | []       -> h ()
      | (k,_)::_ ->
         match arity k with
         | exception Not_found -> fail b "unknown function"; "UNIT"
         | n                   ->
         let (now, later) = (List.filteri (fun i _ -> i < n) args,
                             List.filteri (fun i _ -> i >= n) args) in
         let now = List.map snd now in
         let (f, env) = match known k with
           | Some l when direct l ->
              begin
                match t with
                | Valu(Var _ | Glob _) -> ()
                | Valu(Lam l)          -> code (arity l.node) l
                | _                    -> ignore (h ())
              end;
              (code_name l, [])
           | Some l               -> (code_name l, [h ()])
           | None                 ->
              let h = name b (h ()) in
              (Printf.sprintf "((val (*)(%s))F(%s)[0])" (params (n+1)) h, [h])
         in
         let e = Printf.sprintf "%s(%s)" f (String.concat ", " (now @ env)) in
         if later = [] then e else
           begin
             let y = temp () in
             pr b "val %s = %s;\n" y e; fn (fun () -> y) (Valu Unit) later
           end
    in
    fn (fun () -> expr b t) t args

  and fix b x v = match v with
    | _ when x.const <> None -> valu b v
    | Lam _ | Con _ | Rec _  ->
       pr b "val %s;\n" (vname x);
       let e = valu ~into:(vname x) b v in
       if e <> vname x then pr b "%s = %s;\n" (vname x) e;
       vname x
    | _                      -> valu b v

  and term b dest t = match t with
    | Valu _
    | Fix _
    | Proj _         -> let e = expr b t in ret b dest e
    | Appl(t,args)   -> let e = apply b t args in ret ~call:true ~pos:(at_args args) b dest e
    | Let(x,t,u)     -> let_ b x t; term b dest u
    | Save l         ->
       let e = closure b 1 l in
       ret ~call:true b dest (Printf.sprintf "save(%s, %s)" (fun_name l) e)
    | Delm l         ->
       let e = closure b 1 l in
       ret ~call:true b dest (Printf.sprintf "delim(%s, %s)" (fun_name l) e)
    | Rest(x,t)      -> let e = expr b t in pr b "restore(%s, %s);\n" (vname x) e
    | Case(k,v,bs)   -> case b dest k v bs
    | Prnt s         -> pr b "fputs(%s, stdout);\n" (quote s); ret b dest "UNIT"
    | Fail s         -> fail b s

  and fail b s = pr b "pml_abort(%s);\n" (quote s)

  (* The C function with the closure as last argument. *)
  and fun_name l =
    if direct l then (ignore (const (clos_expr l)); code_name l ^ "_env")
    else code_name l

  and case b dest k v bs =
    let e = valu b v in
    let x = if List.length bs > 1 || List.exists (fun (_,y,_) -> used y) bs then
              name b e else e in
    let bs = List.map (fun (c,y,t) -> (c, y, t, constrs.shape k c)) bs in
    let tagged = constrs.tagged k in
    let start = if tagged then 1 else 0 in
    let branch (c,y,t,s) =
      let arg = match s with
        | Atoms                          -> "UNIT"
        | _ when constrs.merged k c      -> x
        | Blocks                         -> Printf.sprintf "F(%s)[%d]" x start
        | Both                           -> Printf.sprintf "ARG(%s)" x
      in
      if used y then pr b "val %s = %s;\n" (vname y) arg;
      term b dest t
    in
    let all s = List.for_all (fun (_,_,_,r) -> r = s) bs in
    let tag () =
      if all Atoms then Printf.sprintf "ATOM_INDEX(%s)" x
      else if tagged then
        Printf.sprintf (if all Blocks then "BLOCK_INDEX(%s)" else "INDEX(%s)") x
      else
        let (c,_,_,_) = List.find (fun (_,_,_,s) -> s = Blocks) bs in
        Printf.sprintf "(IS_ATOMIC(%s) ? ATOM_INDEX(%s) : %d)" x x (index info c)
    in
    let comment c = Printf.sprintf "/* %s */" c in
    match bs with
    | []        -> fail b "unknown constructor"
    | [br]      -> branch br
    | [(c1,_,_,s1) as b1; (c2,_,_,s2) as b2]  ->
       let test = match (s1, s2) with
         | (Atoms , Blocks) -> Printf.sprintf "IS_ATOMIC(%s)" x
         | (Blocks, Atoms ) -> Printf.sprintf "!IS_ATOMIC(%s)" x
         | _                -> Printf.sprintf "%s == %d" (tag ()) (index info c1)
       in
       pr b "if (%s) { %s%s\n" test (comment c1) (at k);
       branch b1;
       pr b "} else { %s\n" (comment c2);
       branch b2;
       pr b "}\n"
    | _         ->
       pr b "switch (%s) {%s\n" (tag ()) (at k);
       let fn i ((c,_,_,_) as br) =
         if i = List.length bs - 1 then pr b "default: { %s\n" (comment c)
         else pr b "case %d: { %s\n" (index info c) (comment c);
         branch br;
         if dest <> Return then pr b "break;\n";
         pr b "}\n"
       in
       List.iteri fn bs;
       pr b "}\n"
  in
  (* Each file is a structure, with a function to compute its fields. *)
  let main = Buffer.create 1000 in
  let file (f, defs) =
    file := f;
    let name = ascii f in
    let b = Buffer.create 1000 in
    let fields = ref [] in
    let def g =
      match g.gconst with
      | Some _ -> constant g.gterm
      | None   ->
         fields := Printf.sprintf "val %s;" g.gname :: !fields;
         let (_, pos) = position (g.gfile, g.gpos, 0) in
         pr b "{ /* %s */\n" pos;
         term b (Assign (glob_expr g)) g.gterm;
         pr b "}\n"
    in
    List.iter def defs;
    if !fields <> [] then
      begin
        pr structs "/* %s */\nstatic struct {\n%s\n} %s;\n\n" f
          (String.concat "\n" (List.rev !fields)) name;
        pr codes "/* %s */\nstatic void init_%s(void) {\n" f name;
        Buffer.add_buffer codes b;
        pr codes "}\n\n";
        pr main "init_%s();\n" name
      end
  in
  List.iter file files;
  (* Constant closures, for the functions that are also used as values. *)
  let clos _ (n, l) =
    if closed l && Hashtbl.mem closures (clos_expr l) then
      begin
        let slots = if l.laz then ", UNIT, UNIT" else "" in
        if direct l then
          begin
            let xs = List.init n (Printf.sprintf "x%d") in
            pr decls "static val %s_env(%s, val env) {\nreturn %s(%s);\n}\n"
              (code_name l) (String.concat ", " (List.map ((^) "val ") xs))
              (code_name l) (String.concat ", " xs)
          end;
        pr decls "static val %s[] = { (val)%s%s };\n" (clos_name l)
          (if direct l then code_name l ^ "_env" else code_name l) slots
      end
  in
  Hashtbl.iter clos done_;
  pr main "return 0;\n}\n";
  output_string ch Runtime.code;
  output_string ch "\n/* Program */\n\n";
  let head = Buffer.create 100 in
  pr head "int main(int argc, char **argv) {\npml_init(argv, %d);\n" !max_size;
  Buffer.add_buffer head main;
  pr decls "\n";
  let all = Buffer.create 100000 in
  List.iter (Buffer.add_buffer all) [structs; decls; codes; head];
  indent ch all

(** {5 Main function} *)

let cc   = ref "cc -O2 -fno-strict-aliasing"
let nogc = ref false

let compile : Flow_abs.edges -> unit = fun edges ->
  match !output with
  | None    -> ()
  | Some fn ->
  let terms = Hashtbl.create 101 in
  let def d =
    let id = Live.value_id d in
    try Hashtbl.find terms id with Not_found ->
      let t = Erase.term_erasure d.value_orig in
      Hashtbl.add terms id t; t
  in
  let root d = TValu(VVdef(d)) in
  let roots_t = List.rev_map root !roots in
  (* we only use the edges of accessible definitions *)
  let rec fixpoint ids =
    let fn ((name,_) as id, _) = name = "" || Hashtbl.mem ids id in
    let users = Flow.users (List.concat_map snd (List.filter fn edges)) in
    let live = Live.compute users def roots_t in
    if Hashtbl.length live.defs > Hashtbl.length ids then fixpoint live.defs
    else (users, live)
  in
  let (users, live) = fixpoint (Hashtbl.create 11) in
  let layout = Layout.compute (Live.links users live) in
  Layout.log layout;
  let users k = List.filter (Hashtbl.mem live.nodes) (users k) in
  let tbl () = Hashtbl.create 1001 in
  let info = { live; layout; users; terms = def; globs = tbl (); defs = ref []
             ; file = ref ""; name = ref ""; deps = tbl ()
             ; lams = tbl (); apps = tbl (); cons = tbl () } in
  List.iter (fun d -> ignore (glob info d)) (List.rev !roots);
  let to_file fn =
    let ch = open_out fn in
    to_c info ch; close_out ch
  in
  if Filename.check_suffix fn ".c" then to_file fn else
    begin
      let tmp = Filename.temp_file "pml" ".c" in
      to_file tmp;
      let opts = if !nogc then "-DPML_NOGC" else "-lgc" in
      let cmd = Printf.sprintf "%s -o %s %s %s" !cc (Filename.quote fn)
                  (Filename.quote tmp) opts in
      let r = Sys.command cmd in
      if r = 0 then Sys.remove tmp else
        (Output.err_msg "The C compiler failed on %s." tmp; exit 1)
    end
