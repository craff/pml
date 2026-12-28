(** Compilation to LLVM. Every value is a word. The flow graph gives the live code,
    the positions of the fields and the functions that an application may call. *)

open Extra
open Ast
open Ir

(** Name of the executable, or of the LLVM file, when compiling. *)
let output : string option ref = ref None

(** True for the file given on the command line, when compiling. *)
let is_root () = !output <> None && match !Env.parents with
  | [_] -> true
  | _   -> false

(** Definitions of the root file, last first. *)
let roots : value list ref = ref []

(** {5 Representation of constructors} *)

(** Constructors with or without argument, in a case analysis. *)
type shape = Atoms | Blocks | Both

type constrs =
  { shape  : Flow.t -> string -> shape
  (** constructors that may reach a case *)
  ; tagged : Flow.t -> bool
  (** is the index of the constructor in the header of the blocks used ? *)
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

(** {5 Positions and variables} *)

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

(** Variables that are used. *)
let used_vars : (string * glob list) list -> var -> bool = fun files ->
  let tbl = Hashtbl.create 1001 in
  let rec valu v = match v with
    | Var x           -> Hashtbl.replace tbl x.id ()
    | Lam l           -> term l.body
    | Con(_,_,Some v) -> valu v
    | Rec(_,fs)       -> List.iter (fun (_,v) -> valu v) fs
    | Tab(_,_,_,l)    -> List.iter valu l
    | Con(_,_,None)
    | Glob _
    | Num _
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
    | Oper(_,_,vs,_)  -> List.iter valu vs
    | Nat(v,_,_)      -> valu v
    | Arr(_,_,_,vs,_) -> List.iter valu vs
    | Prnt _
    | Clock _
    | Fail _          -> ()
  in
  List.iter (fun (_,defs) -> List.iter (fun g -> term g.gterm) defs) files;
  fun x -> Hashtbl.mem tbl x.id

(** {5 Low level code} *)

(** Operands: constants, or variables, which contain values, or raw machine integers
    when this is said. *)
type op = Cst of const | Loc of string

(** Type of the indexes of a new array: this one, or the one of another array. *)
type index_type = Index of Prim.kind | Same_index of op

(** Contents of a new array: an element, or nothing yet. In the second case, the array has
    the representation of the given one if it is not known before. *)
type contents = Element of op list | Like of op | Nothing

type callee =
  | Direct  of string
  | Closure of op          (** also the last argument *)
  | Runtime of string

type call =
  { fn    : callee
  ; args  : op list
  ; raws  : op list        (** arguments that are raw integers *)
  ; res   : Repr.kind
  ; alloc : [ `Yes | `No | `Fun of string ]
  (** may this call allocate ? If it depends on a function, we give its name *) }

(** Kind of a block, for the GC. *)
type kind =
  | Values of int                              (** index of the constructor *)
  | Number                                     (** machine integer *)
  | Closure_block                              (** address of the code, and values *)
  | Static
  | Lazy_block

type instr =
  | Move  of string * op
  | Load  of string * op * int
  | Dyn   of string * op * int                 (** position modulo the size *)
  | Arg   of string * op                       (** if it may be atomic *)
  | Alloc of string * (int * int) * kind * (int * op) list
  (** variable, number of values and of raw integers, kind, fields that are values *)
  | Store of string * int * op
  | Call  of string list * call                (** one or two variables, see [parts] *)
  | Print of string
  | Lazy  of string * op                       (** set the value of a lazy block *)
  | Value of string * op                       (** get the value of a lazy block *)
  | Start of string                            (** computation of a lazy block *)
  | Spawn of string                            (** another thread may compute it *)
  | Tick of string * op * op
  (** number of the clock, zero, and block of the next number *)
  | Write of string * op * (int * op) list
  | Last  of string * op                       (** last copy of a block *)
  (** the block of an old record, with some new fields *)
  | Unbox of string * op * int                 (** read a raw integer *)
  | Dyn_raw of string * op * int
  (** the same after the values, with a position modulo the number of raw integers *)
  | Arg_raw of string * op                     (** the first word, if it may be atomic *)
  | Fill  of string * int * op                 (** write a raw integer *)
  | Load_mixed of string * string * op * int * int * Prim.kind * bool
  (** Value and raw integer, one of them is used. Position in the block and in the mask,
      type of the integers, and is it possibly atomic ? *)
  | Load_packed of string * string * op * Repr.packed
  | Pack  of string * bool * (Repr.packed * op * op) list
  (** Write all the packed fields. If the block is the last one, free the unused words. *)
  | Fill_mixed of string * int * int * op * op (** write one of them, in a new block *)
  | Load_small of string * op * int * Repr.small * bool
  (** raw integer, or constructor: position in the header, and is it possibly atomic ? *)
  | Fill_small of string * int * Repr.small * op (** in a new block *)
  | Size  of string * Prim.kind * op * op
  (** number of indexes between these bounds *)
  | New_array of string * Repr.array * index_type * op * op * contents
  (** Number of elements, first index, and possibly an element that all the array contains.
      Without it, an array with several representations is empty. *)
  | Copy_array of string * op
  | Length of string * op
  | Index_mark of string * op                  (** type of the indexes, as a mark *)
  | First of string * op                       (** if it is in the array *)
  | View  of string * op * int
  (** Part of a view: the array, the number of elements, or the index of the first one. *)
  | Cut   of string * Prim.kind * op * op * op
  (** number of elements before an index, from the number and the first index *)
  | Copy_view of string * Repr.array * op list (** array, from the parts of a view *)
  | Join_views of string * Repr.array * op list (** the same for two views *)
  | Get_elem of string list * Repr.array * op * op
  | Put_elem of op * Repr.array * op * op list
  | Fit of string * string * op * op * op
  (** array and element, such that the element can be put in the array *)
  | Open  of string * string * op
  (** the same as [Load_mixed], from a value that is possibly a block with an integer *)
  | Box   of string * op                       (** block with a raw integer *)
  | Prim  of string * Prim.kind * Prim.op * op list * (op * op) option
  (** Operation on raw integers. For a test, the values of the result. *)

(** Index of the constructor of a value. *)
type tag =
  | Atoms_tag
  | Blocks_tag
  | Any_tag
  | Same_tag of int                            (** all the blocks have this index *)

type test =
  | Atomic  of op
  | Block   of op
  | Has_tag of tag * op * int * int          (** which one of two indices ? *)
  | Done    of op                              (** lazy value already computed *)
  | Taken   of op                              (** another thread computes it *)
  | Zero    of op                              (** raw integer *)
  | Is_raw  of op                              (** is there an integer instead ? *)

type code =
  | Ret    of op list                          (** see [parts] *)
  | Tail   of call
  | Yield  of op list                          (** result of a [Join] *)
  | Seq    of instr * code
  | Join   of (string * bool) list * code * code
  (** variables, are they raw integers ? *)
  | If     of (test * code) list * code      (** last: if all the tests are false *)
  | Switch of tag * op * (int * code) list
  (** the last one is the default case *)
  | Abort  of string
  | Throw  of string * op

type low_fun =
  { name   : string
  ; params : string list
  ; raws   : string list (** parameters that are raw integers *)
  ; res    : Repr.kind
  ; env    : bool        (** is the closure an argument ? *)
  ; where  : string      (** comment *)
  ; code   : code
  ; closed : const option (** constant closure *)
  ; lazy_  : laz }

(** The registers for a kind: do they contain raw integers ? *)
let parts : Repr.kind -> bool list = fun k -> match k with
  | Word  -> [false]
  | Raw _ -> [true]
  | Mixed -> [false; true]

let test_op t = match t with
  | Atomic o | Block o | Has_tag(_,o,_,_) | Done o | Taken o | Zero o | Is_raw o -> o

(** All the branches of a test. *)
let branches c = match c with
  | If(l,d)       -> List.map snd l @ [d]
  | Switch(_,_,l) -> List.map snd l
  | _             -> []

let map_branches f c = match c with
  | If(l,d)       -> If(List.map (fun (t,c) -> (t, f c)) l, f d)
  | Switch(t,o,l) -> Switch(t, o, List.map (fun (n,c) -> (n, f c)) l)
  | c             -> c

(** Operands of the tests. *)
let tested c = match c with
  | If(l,_)       -> List.map (fun (t,_) -> test_op t) l
  | Switch(_,o,_) -> [o]
  | _             -> []

let may_alloc : (string -> bool) -> call -> bool = fun allocates c ->
  match c.alloc with
  | `Yes   -> true
  | `No    -> false
  | `Fun f -> allocates f

(** Functions that may allocate, or call another one that may. *)
let allocating : low_fun list -> string -> bool = fun funs ->
  let tbl = Hashtbl.create 101 in
  let call = may_alloc (Hashtbl.mem tbl) in
  let rec code c = match c with
    | Seq(i,c)    ->
       (match i with
        | Alloc _ | New_array _ | Copy_array _ | Fit _
        | Box _     -> true
        | Write _   -> true   (* the old fields must be read before *)
        | Call(_,c) -> call c
        | _         -> false) || code c
    | Tail c      -> call c
    | Join(_,c,d) -> code c || code d
    | If _ | Switch _ -> List.exists code (branches c)
    | Ret _ | Yield _ | Abort _ -> false
    (* the allocation pointer is given to the continuation *)
    | Throw _                   -> true
  in
  let rec fix () =
    let fn b f =
      if not (Hashtbl.mem tbl f.name) && code f.code then
        (Hashtbl.add tbl f.name (); true)
      else b
    in
    if List.fold_left fn false funs then fix ()
  in
  fix (); Hashtbl.mem tbl

(** Operands that these instructions write in a block. *)
let written i = match i with
  | Fill(_,_,o) | Fill_small(_,_,_,o) -> [o]
  | Fill_mixed(_,_,_,p,r)             -> [p; r]
  | Pack(_,_,l)                       -> List.concat_map (fun (_,p,r) -> [p; r]) l
  | _                                 -> []

(** Is a variable used by the code ? *)
let uses : string -> code -> bool = fun x c ->
  let op o = o = Loc x in
  let call (c : call) = List.exists op (c.args @ c.raws) in
  let rec code c = match c with
    | Ret l | Yield l -> List.exists op l
    | Tail c          -> call c
    | Seq(i,c)        -> instr i || code c
    | Join(_,c,d)     -> code c || code d
    | If _ | Switch _ -> List.exists op (tested c) || List.exists code (branches c)
    | Abort _         -> false
    | Throw(k,o)      -> k = x || op o
  and instr i = match i with
    | Move(_,o) | Load(_,o,_) | Dyn(_,o,_) | Arg(_,o) | Value(_,o)
    | Unbox(_,o,_) | Dyn_raw(_,o,_) | Arg_raw(_,o) | Box(_,o)
    | Load_mixed(_,_,o,_,_,_,_) | Load_packed(_,_,o,_) | Open(_,_,o) | Load_small(_,o,_,_,_) -> op o
    | Pack(y,_,l)             -> y = x || List.exists (fun (_,p,r) -> op p || op r) l
    | Size(_,_,a,b)           -> op a || op b
    | New_array(_,_,k,a,b,l)  ->
       let l = match l with Element l -> l | Like t -> [t] | Nothing -> [] in
       List.exists op (a::b::l) || (match k with Same_index t -> op t | Index _ -> false)
    | Copy_array(_,o) | Length(_,o) | Index_mark(_,o) | First(_,o) | View(_,o,_) -> op o
    | Cut(_,_,a,b,c)          -> op a || op b || op c
    | Copy_view(_,_,l) | Join_views(_,_,l) -> List.exists op l
    | Get_elem(_,_,a,b)       -> op a || op b
    | Put_elem(a,_,b,l)       -> List.exists op (a::b::l)
    | Fit(_,_,a,b,c)          -> op a || op b || op c
    | Fill_small(y,_,_,o)     -> y = x || op o
    | Fill_mixed(y,_,_,p,r)   -> y = x || op p || op r
    | Prim(_,_,_,os,None)       -> List.exists op os
    | Prim(_,_,_,os,Some(t,f))  -> List.exists op (t::f::os)
    | Alloc(_,_,_,fs)         -> List.exists (fun (_,o) -> op o) fs
    | Last(_,o)               -> op o
    | Write(_,o,fs)           -> op o || List.exists (fun (_,o) -> op o) fs
    | Store(y,_,o) | Fill(y,_,o) | Lazy(y,o) -> y = x || op o
    | Call(_,c)               -> call c
    | Print _                 -> false
    | Tick(_,o,p)             -> op o || op p
    | Start y | Spawn y       -> y = x
  in
  code c

(** Remove the useless parameters of the functions that are always called directly, for
    instance the proofs: they are not used, except to give them to other useless ones. *)
let remove_params : (low_fun -> bool) -> low_fun list -> low_fun list = fun direct funs ->
  let useless = Hashtbl.create 101 in
  let filter g l = match Hashtbl.find_opt useless g with
    | Some (ps,_) -> List.concat (List.map2 (fun b o -> if b then [] else [o]) ps l)
    | None        -> l
  and filter_raws g l = match Hashtbl.find_opt useless g with
    | Some (_,rs) -> List.concat (List.map2 (fun b o -> if b then [] else [o]) rs l)
    | None        -> l
  in
  let call c = match c.fn with
    | Direct g -> { c with args = filter g c.args; raws = filter_raws g c.raws }
    | _        -> c
  in
  let rec code c = match c with
    | Tail c              -> Tail (call c)
    | Seq(Call(xs,c0),c)  -> Seq(Call(xs, call c0), code c)
    | Seq(i,c)            -> Seq(i, code c)
    | Join(xs,c,d)        -> Join(xs, code c, code d)
    | If _ | Switch _     -> map_branches code c
    | Ret _ | Yield _ | Abort _ | Throw _ -> c
  in
  let all = List.map (fun _ -> true) in
  List.iter (fun f -> if direct f then
                        Hashtbl.replace useless f.name (all f.params, all f.raws)) funs;
  let rec fix () =
    let changed = ref false in
    let test f = match Hashtbl.find_opt useless f.name with
      | None         -> ()
      | Some (ps,rs) ->
         let c = code f.code in
         let still = List.map2 (fun b x -> b && not (uses x c)) in
         let (ps', rs') = (still ps f.params, still rs f.raws) in
         if ps <> ps' || rs <> rs' then
           (Hashtbl.replace useless f.name (ps',rs'); changed := true)
    in
    List.iter test funs; if !changed then fix ()
  in
  fix ();
  List.map (fun f -> { f with params = filter f.name f.params; raws = filter_raws f.name f.raws
                            ; code = code f.code }) funs

(** Number of words allocated without any call. *)
let rec run c = match c with
  | Seq(Box _,c)                          -> 2 + run c
  | Seq(Alloc(_,(n,m),_,_),c)             -> n + m + 1 + run c
  | Seq((Call _ | Lazy _ | Print _ | Tick _ | Write _
        | New_array _ | Copy_array _ | Fit _),_) -> 0
  | Seq(_,c)                              -> run c
  | _                                     -> 0

(** Fields are only read in the branches that use them. A read never moves after an
    allocation or a call that may allocate, because it would keep the block alive. The
    machine integers are not known by the GC: they may be computed and put in a block
    after anything. *)
let rec sink : (string -> bool) -> code -> code = fun allocates c ->
  let sink = sink allocates in
  match c with
  | Seq((Load(x,_,_) | Dyn(x,_,_) | Arg(x,_) | Unbox(x,_,_) | Dyn_raw(x,_,_)
         | Arg_raw(x,_) | Load_small(x,_,_,_,_) | Box(x,_) | Prim(x,_,_,_,_)) as i, c) ->
     let c = sink c in
     if not (uses x c) then c else
     let free = match i with Box _ | Prim _ -> true | _ -> false in
     let rec push c = match c with
       | Seq(j,c) when free && not (uses x (Seq(j, Abort ""))) ->
          Option.map (fun c -> Seq(j,c)) (push c)
       | Join(y,c,d) when free && not (uses x c) ->
          Option.map (fun d -> Join(y,c,d)) (push d)
       | Seq((Load(_,o,_) | Dyn(_,o,_) | Arg(_,o) | Move(_,o) | Unbox(_,o,_)
              | Dyn_raw(_,o,_) | Arg_raw(_,o) | Load_small(_,o,_,_,_)) as j, c)
            when o <> Loc x -> Option.map (fun c -> Seq(j,c)) (push c)
       | Seq(Call(_,cl) as j, c)
            when not (may_alloc allocates cl) && not (List.mem (Loc x) (cl.args @ cl.raws)) ->
          Option.map (fun c -> Seq(j,c)) (push c)
       | Join(y,c,d) when not (uses x d) -> Option.map (fun c -> Join(y,c,d)) (push c)
       | If _ | Switch _ when not (List.mem (Loc x) (tested c))
                           && not (List.for_all (uses x) (branches c)) ->
          let fn c =
            if not (uses x c) then c else
              match push c with Some c -> c | None -> Seq(i,c)
          in
          Some (map_branches fn c)
       | _ -> None
     in
     (match push c with Some c -> c | None -> Seq(i,c))
  | Seq(Move(x,_) as i, c) -> let c = sink c in if uses x c then Seq(i,c) else c
  | Seq(i,c)    -> Seq(i, sink c)
  | Join(x,c,d) -> Join(x, sink c, sink d)
  | If _ | Switch _ -> map_branches sink c
  | Ret _ | Tail _ | Yield _ | Abort _ | Throw _ -> c

(** {5 Last copies of the blocks} *)

module S = Set.Make(String)

(** Can this instruction move a block, or do more than reading and writing integers? The
    function says it for the other functions of the program. *)
let may_move : (string -> bool) -> instr -> bool = fun moves i -> match i with
  | Move _ | Load _ | Dyn _ | Arg _ | Unbox _ | Dyn_raw _ | Arg_raw _
  | Load_mixed _ | Load_packed _ | Open _ | Load_small _ | Size _ | Length _ | Index_mark _
  | First _ | View _ | Cut _ | Get_elem _ | Prim _ | Print _ | Last _ | Write(_,_,[]) -> false
  | Put_elem(_,a,_,_)           ->
     (match a.elements with Numbers _ | Small _ -> false | Values | Dynamic -> true)
  | Call(_, { fn = Direct f; _ }) -> moves f
  | _                           -> true

(** A block may be copied while there are still addresses of the old copy. This does not
    matter to read a field that does not change, but the program must write in the last
    copy. This function adds the instructions [Last]. They are not needed for a block that
    has just been created or written, if nothing may have moved it since. If a function
    writes in the block of an argument, the functions that call it give the last copy, so
    it is only computed once for a loop. *)
let add_last : (low_fun -> bool) -> low_fun list -> low_fun list = fun is_used funs ->
  let moving = Hashtbl.create 101 in
  let rec moves c = match c with
    | Seq(i,c)                -> may_move (Hashtbl.mem moving) i || moves c
    | Tail { fn = Direct f; _ } -> Hashtbl.mem moving f
    | Tail _ | Throw _        -> true
    | Join(_,c,d)             -> moves c || moves d
    | If _ | Switch _         -> List.exists moves (branches c)
    | Ret _ | Yield _ | Abort _ -> false
  in
  (* add elements to a table until nothing changes *)
  let rec fix tbl fn =
    let n = Hashtbl.length tbl in
    List.iter fn funs; if Hashtbl.length tbl > n then fix tbl fn
  in
  fix moving (fun f -> if moves f.code then Hashtbl.replace moving f.name ());
  (* the arguments that are written: only for functions which are always called directly *)
  let written = Hashtbl.create 101 in
  let direct f = not (is_used f || f.env || f.lazy_ <> NoLz) in
  let is_written f i = Hashtbl.mem written (f, i) in
  let same = Hashtbl.create 101 in      (* variables that are defined by [Move] *)
  (* the functions whose result may be an old copy *)
  let old_result = Hashtbl.create 101 in
  let rec code f write env yields c =
    let last env o = match o with Loc x -> S.mem x env | Cst _ -> false in
    let call env c = match c.fn with
      | Direct g ->
         let arg (before, i, args) o =
           if not (is_written g i) then (before, i+1, o :: args)
           else if last env o then (write o; (before, i+1, o :: args))
           else
             let x = Printf.sprintf "last.%d" (new_id ()) in
             ((fun c -> before (Seq(Last(x,o), c))), i+1, Loc x :: args)
         in
         let (before, _, args) = List.fold_left arg ((fun c -> c), 0, []) c.args in
         (before, { c with args = List.rev args }, c.res = Repr.Word && not (Hashtbl.mem old_result g))
      | _        -> ((fun c -> c), c, false)
    in
    match c with
    | Ret l       ->
       (match l with
        | [o] when last env o -> ()
        | _                   -> Hashtbl.replace old_result f.name ());
       c
    | Yield l     -> yields := (env, List.map (last env) l) :: !yields; c
    | Tail c      ->
       let (before, c, is_last) = call env c in
       if not is_last then Hashtbl.replace old_result f.name ();
       before (Tail c)
    | Join(xs,c,d) ->
       let ys = ref [] in
       let c = code f write env ys c in
       let after = match !ys with
         | []         -> S.empty
         | (e,_)::l   -> List.fold_left (fun e (e',_) -> S.inter e e') e l
       in
       let add (e, i) (x,_) =
         ((if List.for_all (fun (_,l) -> List.nth l i) !ys then S.add x e else e), i+1) in
       let (after, _) = List.fold_left add (after, 0) xs in
       Join(xs, c, code f write after yields d)
    | If _ | Switch _ -> map_branches (code f write env yields) c
    | Abort _ | Throw _ -> c
    | Seq(i,c)    ->
       let (before, i, news) = match i with
         | Write(x,o,fs) when last env o -> write o; ((fun c -> c), i, [x])
         | Write(x,o,fs) ->
            let y = Printf.sprintf "last.%d" (new_id ()) in
            ((fun c -> Seq(Last(y,o), c)), Write(x, Loc y, fs), [x])
         | Call(x,c)     ->
            let (before, c, is_last) = call env c in
            (before, Call(x,c), if is_last then x else [])
         | Move(x,o) when last env o -> Hashtbl.replace same x o; ((fun c -> c), i, [x])
         | Fit(x,_,o,_,_) when last env o -> ((fun c -> c), i, [x])
         | Alloc(x,_,_,_) | New_array(x,_,_,_,_,_) | Copy_array(x,_) | Last(x,_) ->
            ((fun c -> c), i, [x])
         | _             -> ((fun c -> c), i, [])
       in
       let env = match i with
         | Put_elem(Loc t,_,_,_) when S.mem t env && may_move (Hashtbl.mem moving) i ->
            S.singleton t
         | _ -> if may_move (Hashtbl.mem moving) i then S.empty else env
       in
       before (Seq(i, code f write (List.fold_right S.add news env) yields c))
  in
  let index f x =
    let rec fn i l = match l with
      | []   -> None
      | y::l -> if x = y then Some i else fn (i+1) l
    in
    fn 0 f.params
  in
  let find_written f =
    if direct f then
      let rec write o = match o with
        | Loc x when Hashtbl.mem same x -> write (Hashtbl.find same x)
        | Loc x -> Option.iter (fun i -> Hashtbl.replace written (f.name, i) ()) (index f x)
        | Cst _ -> ()
      in
      ignore (code f write (S.of_list f.params) (ref []) f.code)
  in
  fix written find_written;
  Hashtbl.reset old_result;
  let add f =
    let is_last x = match index f x with Some i -> is_written f.name i | None -> false in
    { f with code = code f ignore (S.of_list (List.filter is_last f.params)) (ref []) f.code }
  in
  fix old_result (fun f -> ignore (add f));
  List.map add funs

(** {5 Production of LLVM} *)

module M = Layout.M

(** Values are pointers in the address space 1: LLVM knows that the GC may change
    them during a call. A function that may allocate has the allocation pointer as first
    argument, and gives it back with its result. *)
let gc = "ptr addrspace(1)"

(** What comes before the program: the functions with a frame that the GC must read, or
    that are called by the C code. *)
let prelude = {llvm|
attributes #0 = { nounwind }
!0 = !{!"branch_weights", i32 1, i32 1000000} ; for the calls of the GC
!1 = !{!"branch_weights", i32 16, i32 1}
!2 = !{!"branch_weights", i32 1, i32 16}
!3 = !{!"branch_weights", i32 1000000, i32 1}
; the bounds of the arrays and the headers are never in the same place as the elements
!4 = !{!"pml"}
!5 = !{!"header", !4}
!6 = !{!"element", !4}
!7 = !{!5, !5, i64 0}
!8 = !{!6, !6, i64 0}
attributes #1 = { nounwind "gc-leaf-function" }
declare ptr @llvm.frameaddress.p0(i32)
declare ptr @pml_collect(ptr, i64)
declare i32 @pml_full(ptr, i64)
declare void @pml_print(ptr)
declare ptr @pml_tick(ptr, ptr)
declare void @pml_abort(ptr)
declare i64 @pml_array_size(i64, i64, i64)
declare i64 @pml_minor_size(i64)
declare ptr @pml_new_array(ptr, i64, i64, i64, i64)
declare i64 @pml_repr(ptr)
declare i64 @pml_index(ptr)
declare ptr @pml_index_mark(ptr)
declare { ptr, i64 } @pml_get(ptr, i64)
declare void @pml_put_value(ptr, i64, ptr)
declare void @pml_put_raw(ptr, i64, i64, i64, i64)
declare void @pml_put(ptr, i64, ptr, i64)
declare void @pml_fill(ptr, i64, i64, i64, i64)
declare i64 @pml_copy_size(ptr)
declare ptr @pml_copy(ptr, ptr)
declare ptr @pml_copy_view(ptr, i64, i64, i64)
declare ptr @pml_join(ptr, i64, i64, ptr, i64, i64, i64)
declare i64 @pml_fit_size(ptr, ptr)
declare void @pml_fit(ptr, ptr, ptr, i64)
declare ptr @pml_fit_array()
declare ptr @pml_fit_element()
declare void @pml_restore(ptr, ptr, ptr)
declare i32 @pml_is_done(ptr)
declare ptr @pml_result(ptr)
declare void @pml_start_lazy(ptr)
declare void @pml_set_lazy(ptr, ptr)
declare void @pml_spawn(ptr)
declare ptr @pml_last(ptr)
declare void @pml_write(ptr, i64, ptr)
declare i32 @pml_take_task(ptr)
declare ptr @pml_global(ptr)
declare void @pml_add_static(ptr)
declare ptr @pml_arg(i64)
declare ptr @pml_enter(ptr)
declare void @pml_leave(ptr)
declare void @pml_set_root(ptr)
declare ptr @pml_get_root()
declare { ptr, ptr } @pml_capture(ptr)
declare ptr @pml_restored()
declare { ptr, ptr } @pml_wait(ptr)

; The GC only updates the values in the address space 1, which are not in a structure.
; The conversions use an empty assembly instruction, that LLVM cannot move after a call,
; nor remove when the same one was done before a call. The results of functions leave the
; structures in [prepare_gc].
define internal ptr @raw(ptr addrspace(1) %v) alwaysinline #1 {
  %r = call ptr asm sideeffect "", "=r,0"(ptr addrspace(1) %v) #1
  ret ptr %r
}
define internal ptr addrspace(1) @val(ptr %p) alwaysinline #1 {
  %v = call ptr addrspace(1) asm sideeffect "", "=r,0"(ptr %p) #1
  ret ptr addrspace(1) %v
}

define internal { ptr, ptr addrspace(1) } @pml_delim(ptr %hp, ptr addrspace(1) %env, ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), double, double, double, double) noinline #0 gc "statepoint-example" {
  %f = load ptr, ptr addrspace(1) %env
  %here = call ptr @llvm.frameaddress.p0(i32 0)
  %old = call ptr @pml_enter(ptr %here) #1
  %r = call { ptr, ptr addrspace(1) } %f(ptr %hp, ptr addrspace(1) null, ptr addrspace(1) %env, ptr addrspace(1) undef, ptr addrspace(1) undef, ptr addrspace(1) undef, double undef, double undef, double undef, double undef)
  call void @pml_leave(ptr %old) #1
  ret { ptr, ptr addrspace(1) } %r
}

; [pml_capture] returns once with the continuation, and then without it each time it is
; used. The closure is not in the frame, because the continuation would keep it.
define internal { ptr, ptr addrspace(1) } @pml_save(ptr %hp, ptr addrspace(1) %env, ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), double, double, double, double) noinline #0 gc "statepoint-example" {
  %e = call ptr @raw(ptr addrspace(1) %env) #1
  call void @pml_set_root(ptr %e) #1
  %c = call { ptr, ptr } @pml_capture(ptr %hp)
  %hp1 = extractvalue { ptr, ptr } %c, 0
  %k = extractvalue { ptr, ptr } %c, 1
  %again = icmp eq ptr %k, null
  br i1 %again, label %resume, label %first
first:
  %e1 = call ptr @pml_get_root() #1
  %env1 = call ptr addrspace(1) @val(ptr %e1) #1
  %k1 = call ptr addrspace(1) @val(ptr %k) #1
  %f = load ptr, ptr addrspace(1) %env1
  %r = musttail call { ptr, ptr addrspace(1) } %f(ptr %hp1, ptr addrspace(1) %k1, ptr addrspace(1) %env1, ptr addrspace(1) undef, ptr addrspace(1) undef, ptr addrspace(1) undef, double undef, double undef, double undef, double undef)
  ret { ptr, ptr addrspace(1) } %r
resume:
  %v = call ptr @pml_restored() #1
  %v1 = call ptr addrspace(1) @val(ptr %v) #1
  %r0 = insertvalue { ptr, ptr addrspace(1) } undef, ptr %hp1, 0
  %r1 = insertvalue { ptr, ptr addrspace(1) } %r0, ptr addrspace(1) %v1, 1
  ret { ptr, ptr addrspace(1) } %r1
}

define internal { ptr, ptr addrspace(1) } @pml_wait_task(ptr %hp, ptr addrspace(1) %v, ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), double, double, double, double) noinline #0 gc "statepoint-example" {
  %e = call ptr @raw(ptr addrspace(1) %v) #1
  call void @pml_set_root(ptr %e) #1
  %c = call { ptr, ptr } @pml_wait(ptr %hp)
  %hp1 = extractvalue { ptr, ptr } %c, 0
  %r = extractvalue { ptr, ptr } %c, 1
  %r1 = call ptr addrspace(1) @val(ptr %r) #1
  %r2 = insertvalue { ptr, ptr addrspace(1) } undef, ptr %hp1, 0
  %r3 = insertvalue { ptr, ptr addrspace(1) } %r2, ptr addrspace(1) %r1, 1
  ret { ptr, ptr addrspace(1) } %r3
}

; A task, computed by another thread.
define ptr @pml_run(ptr %hp, ptr %f, ptr %v) noinline #0 gc "statepoint-example" {
  %v1 = call ptr addrspace(1) @val(ptr %v) #1
  %r = call { ptr, ptr addrspace(1) } %f(ptr %hp, ptr addrspace(1) null, ptr addrspace(1) %v1, ptr addrspace(1) undef, ptr addrspace(1) undef, ptr addrspace(1) undef, double undef, double undef, double undef, double undef)
  %hp1 = extractvalue { ptr, ptr addrspace(1) } %r, 0
  ret ptr %hp1
}
|llvm}

(** All the functions have the same number of parameters, which are in registers: this is
    what LLVM needs for [musttail]. The other arguments are written in an array, and read
    at the beginning of the function. *)
let in_registers = 5

(** The raw integers are in the registers of floating point numbers, that are always free.
    The other ones are in blocks. *)
let raw_registers = 4

(** Kind for each argument: there are not enough registers for all the raw integers. *)
let limit_raws : Repr.kind list -> Repr.kind list = fun l ->
  let fn (nb, l) k =
    if k = Repr.Word || nb = raw_registers then (nb, Repr.Word :: l) else (nb + 1, k :: l) in
  List.rev (snd (List.fold_left fn (0, []) l))

let with_raws l raws =
  l @ raws @ List.init (raw_registers - List.length raws) (fun _ -> "double undef")

let split_args l =
  assert (List.length l <= 1024);          (* MAX_ARGS in runtime.c *)
  let l = List.mapi (fun i x -> (i - in_registers, x)) l in
  let (l1, l2) = List.partition (fun (i,_) -> i < 0) l in
  (List.map snd l1, l2)

let arg_slot b i =
  let x = Printf.sprintf "%%a.%d" (new_id ()) in
  Printf.bprintf b "  %s = call ptr @pml_arg(i64 %d) #1\n" x i; x

(** Print what is before a call, and return the arguments with their types. *)
let pass_args b values =
  let (l1, l2) = split_args values in
  let fn (i,v) = Printf.bprintf b "  store %s %s, ptr %s\n" gc v (arg_slot b i) in
  List.iter fn l2;
  let missing = List.init (in_registers - List.length l1) (fun _ -> "undef") in
  List.map (fun v -> gc ^ " " ^ v) (l1 @ missing)

(** The parameters with their types. The function prints the beginning of the body. *)
let get_args b names raws =
  let (l1, l2) = split_args names in
  let fn (i,x) =
    let p = arg_slot b i in
    Printf.bprintf b "  %%%s = load %s, ptr %s\n" x gc p
  in
  let missing = List.init (in_registers - List.length l1) (fun _ -> "") in
  let l1 = List.map (fun x -> " %" ^ x) l1 @ missing in
  let real x = Printf.bprintf b "  %%%s = bitcast double %%%s.d to i64\n" x x in
  let missing = List.init (raw_registers - List.length raws) (fun _ -> "double") in
  (List.map (fun x -> gc ^ x) l1 @ List.map (Printf.sprintf "double %%%s.d") raws @ missing,
   fun () -> List.iter fn l2; List.iter real raws)

(** Type of the result of a function, with the allocation pointer ? *)
let result_type hp kind =
  let l = List.map (fun raw -> if raw then "double" else gc) (parts kind) in
  match if hp then "ptr" :: l else l with
  | [ty] -> ty
  | l    -> Printf.sprintf "{ %s }" (String.concat ", " l)

type join =
  { label        : string
  ; raws_join    : bool list
  ; mutable from : (string list * string * string) list }

(** Flag of the blocks that only contain a machine integer without constructor. *)
let boxed_flag = 64

(** Header of a block, see [runtime.c]. *)
let word (values, raws) kind =
  let (k, index) = match kind with
    | Values i      -> (0, i)
    | Number        -> (boxed_flag, 0)
    | Closure_block -> (8, 0)
    | Static        -> (24, 0)
    | Lazy_block    -> (32, 0)
  in
  if values > 1023 || raws > 63 then
    (Output.err_msg "A block with too many fields is needed."; exit 1);
  (index lsl 32) lor (raws lsl 18) lor (values lsl 8) lor k lor 1

(** Constants, except the global variables. *)
let llvm_const c = match c with
  | CUnit      -> "null"
  | CAtom n    -> Printf.sprintf "inttoptr (i64 %d to %s)" (2 * n + 1) gc
  | CClos f    ->
     Printf.sprintf "addrspacecast (ptr getelementptr (i8, ptr @%s_clos, i64 8) to %s)" f gc
  | CCode f    -> Printf.sprintf "addrspacecast (ptr @%s to %s)" f gc
  | CNum(_,n)  ->
     Printf.sprintf "addrspacecast (ptr getelementptr (i8, ptr @num.%Lu, i64 8) to %s)" n gc
  | CMark k    -> Printf.sprintf "inttoptr (i64 %d to %s)" (- 2 * Repr.code k - 3) gc
  | CGlob _    -> assert false

(** Print an operation with [set], which gives the name of the result. The numbers are in
    64 bits, like in {!Prim.wrap}. *)
let llvm_prim set (k : Prim.kind) (o : Prim.op) args =
  let wrap (k : Prim.kind) v =
    if k.bits = 64 then v else
      set (Printf.sprintf "%s i%d %s to i64" (if k.signed then "sext" else "zext") k.bits
             (set (Printf.sprintf "trunc i64 %s to i%d" v k.bits)))
  in
  let two s x y = set (Printf.sprintf "%s i64 %s, %s" s x y) in
  let choose c x y = set (Printf.sprintf "select i1 %s, i64 %s, i64 %s" c x y) in
  let signed s = (if k.signed then "s" else "u") ^ s in
  match (o, args) with
  | (Add   , [x;y]) -> wrap k (two "add" x y)
  | (Sub   , [x;y]) -> wrap k (two "sub" x y)
  | (Mul   , [x;y]) -> wrap k (two "mul" x y)
  | ((Div | Rem), [x;y]) when k.signed && k.bits = 64 ->
     (* the smallest number divided by -1 is an error for the processor *)
     let c = two "icmp eq" y "-1" in
     let z = choose c "1" y in
     if o = Rem then two "srem" x z else choose c (two "sub" "0" x) (two "sdiv" x z)
  | (Div   , [x;y]) -> wrap k (two (signed "div") x y)
  | (Rem   , [x;y]) -> two (signed "rem") x y
  | (Lt    , [x;y]) -> two ("icmp " ^ signed "lt") x y
  | (Leq   , [x;y]) -> two ("icmp " ^ signed "le") x y
  | (Eq    , [x;y]) -> two "icmp eq" x y
  | (Cast k, [x])   -> wrap k x
  | _               -> assert false

(** Option of the compilers. *)
let level = ref "-O2"

(** Number of recursive calls which are not tail calls, and number of instructions. *)
let rec recursive_calls : string -> code -> int * int = fun f c ->
  let sum l = List.fold_left (fun (a,b) (c,d) -> (a + c, b + d)) (0, 1) l in
  match c with
  | Seq(Call(_,{fn = Direct g; _}),c) when g = f -> sum [(1, 0); recursive_calls f c]
  | Seq(_,c)                                     -> sum [recursive_calls f c]
  | Join(_,c,d)                                  -> sum (List.map (recursive_calls f) [c; d])
  | c -> sum (List.map (recursive_calls f) (branches c))

(** Greatest number of recursive calls during one execution of the code. *)
let rec depth_calls : string -> code -> int = fun f c ->
  let max l = List.fold_left max 0 (List.map (depth_calls f) l) in
  match c with
  | Tail {fn = Direct g; _} when g = f           -> 1
  | Seq(Call(_,{fn = Direct g; _}),c) when g = f -> 1 + depth_calls f c
  | Seq(_,c)                                     -> depth_calls f c
  | Join(_,c,d)                                  -> depth_calls f c + depth_calls f d
  | c                                            -> max (branches c)

(** LLVM never inlines a function in itself. So we give it copies: the function calls
    the first one, which calls the second one, etc., and the last one calls the
    function. *)
let copies : low_fun -> int = fun f ->
  if !level = "-O0" || !level = "-O1" then 0 else
  match recursive_calls f.name f.code with
  | (1, n) when n <= 100 -> 3
  | (2, n) when n <= 100 -> 2
  | _                    -> 0

(** Print a function, or a copy of it, called [name]. The recursive calls which are not
    tail calls use the function [next]. *)
let print_llvm :
      (string -> bool) -> (string -> bool) -> bool -> int -> (string -> string) -> Buffer.t ->
      low_fun -> string -> string -> unit =
  fun allocates has_hp parallel index_bits str b f name next ->
  let pr fmt = Printf.bprintf b fmt in
  let fresh x = Printf.sprintf "%s.%d" x (new_id ()) in
  let label () = fresh "L" in
  let block = ref "entry" in
  let start l = pr "%s:\n" l; block := l in
  let set fmt =
    let x = fresh "%v" in
    Printf.ksprintf (fun s -> pr "  %s = %s\n" x s; x) fmt
  in
  let value env o = match o with
    | Loc x              -> (try M.find x env with Not_found -> assert false)
    | Cst (CGlob(f,x))   -> set "load %s, ptr @%s.%s" gc f x
    | Cst c              -> llvm_const c
  in
  let numb env o = match o with
    | Cst (CNum(_,n)) -> Printf.sprintf "%Ld" n
    | Cst CUnit    -> "0"                        (* dead value *)
    | _            -> value env o
  in
  (* for the functions written in C *)
  let raw v = set "call ptr @raw(%s %s) #1" gc v in
  let of_raw p = set "call %s @val(ptr %s) #1" gc p in
  let field v i = set "getelementptr ptr, %s %s, i64 %s" gc v i in
  let load v i = set "load %s, %s %s" gc gc (field v (string_of_int i)) in
  let int v = set "ptrtoint %s %s to i64" gc v in
  let atomic v = set "trunc i64 %s to i1" (int v) in
  let own = has_hp f.name in
  let double n = set "bitcast i64 %s to double" n in
  let ret hp vs =
    let ty = result_type own f.res in
    let real raw v = if raw then "double " ^ double v else gc ^ " " ^ v in
    let vs = List.map2 real (parts f.res) vs in
    match if own then ("ptr " ^ hp) :: vs else vs with
    | [v] -> pr "  ret %s\n" v
    | vs  ->
       let add (r,i) v = (set "insertvalue %s %s, %s, %d" ty r v i, i+1) in
       pr "  ret %s %s\n" ty (fst (List.fold_left add ("undef",0) vs))
  in
  let phi ty l = 
    set "phi %s %s" ty
      (String.concat ", " (List.map (fun (v,l) -> Printf.sprintf "[%s, %%%s]" v l) l))
  in
  (* Test with a value for each case *)
  let choose ?(prof="") c ty yes no =
    let (l1, l2, l3) = (label (), label (), label ()) in
    pr "  br i1 %s, label %%%s, label %%%s%s\n" c l1 l2 prof;
    start l1; let v1 = yes () in let b1 = !block in pr "  br label %%%s\n" l3;
    start l2; let v2 = no () in let b2 = !block in pr "  br label %%%s\n" l3;
    start l3; phi ty [(v1,b1); (v2,b2)]
  in
  let header v =
    let p = set "getelementptr i64, %s %s, i64 -1" gc v in
    if not parallel then set "load i64, %s %s, !tbaa !7" gc p else
      (* it is even, and gives the new address, if another thread has moved the block *)
      let w = set "load atomic i64, %s %s monotonic, align 8" gc p in
      choose ~prof:", !prof !3" (set "trunc i64 %s to i1" w) "i64" (fun () -> w) (fun () ->
        let p = set "getelementptr i64, ptr %s, i64 -1" (set "inttoptr i64 %s to ptr" w) in
        set "load atomic i64, ptr %s monotonic, align 8" p)
  in
  let blocks_index v =
    set "and i64 %s, %d" (set "lshr i64 %s, 32" (header v)) (1 lsl index_bits - 1) in
  let is_raw p = set "icmp slt i64 %s, 0" (int p) in
  let atoms_index v = set "ashr i64 %s, 1" (int v) in
  let tag env t o =
    let v = value env o in
    match t with
    | Atoms_tag  -> atoms_index v
    | Blocks_tag -> blocks_index v
    | Any_tag    ->
       choose (atomic v) "i64" (fun () -> atoms_index v) (fun () -> blocks_index v)
    | Same_tag n ->
       let i = atoms_index v in
       set "select i1 %s, i64 %s, i64 %d" (atomic v) i n
  in
  let test env t = match t with
    | Atomic o       -> atomic (value env o)
    | Block o        -> set "xor i1 %s, true" (atomic (value env o))
    | Has_tag(t,o,n,m) ->
       (* a bit is enough, and LLVM knows how to simplify this test *)
       let rec bit i = if (n lxor m) lsr i land 1 = 1 then i else bit (i + 1) in
       let i = bit 0 in
       let b = set "trunc i64 %s to i1" (set "lshr i64 %s, %d" (tag env t o) i) in
       if n lsr i land 1 = 1 then b else set "xor i1 %s, true" b
    | Is_raw o       -> is_raw (value env o)
    | Zero o         -> set "icmp eq i64 %s, 0" (numb env o)
    | Done o         ->
       set "icmp ne i32 %s, 0"
         (set "call i32 @pml_is_done(ptr %s) #1" (raw (value env o)))
    | Taken o        ->
       set "icmp eq i32 %s, 0"
         (set "call i32 @pml_take_task(ptr %s) #1" (raw (value env o)))
  in
  (* The function and its arguments, and whether it takes the allocation pointer. *)
  let call self env hp c =
    (* the closure given to [save] or [delim] contains the address of its code *)
    let args = match (c.fn, c.args) with
      | (Runtime _, Cst (CCode _)::l) -> l
      | (_, l)                        -> l
    in
    let args = pass_args b (List.map (value env) args) in
    let raws = List.map (fun o -> "double " ^ double (numb env o)) c.raws in
    let args = with_raws args raws in
    let (fn, takes) = match c.fn with
      | Direct g  -> ("@" ^ (if g = f.name then self else g), has_hp g)
      | Runtime f -> ("@pml_" ^ f, true)
      | Closure o -> (set "load ptr, %s %s" gc (value env o), true)
    in
    let args = if takes then ("ptr " ^ hp) :: args else args in
    let args = String.concat ", " args in
    let attr = match c.alloc with `Fun f when not (allocates f) -> 1 | _ -> 0 in
    let ty = result_type takes c.res in
    (Printf.sprintf "%s %s(%s) #%d" ty fn args attr, takes)
  in
  (* the values are in the order of [parts] *)
  let result env hp (c : call) =
    let kind = c.res in
    let (c, takes) = call next env hp c in
    let r = set "call %s" c in
    let ty = result_type takes kind in
    let nb = List.length (parts kind) in
    let part i raw =
      let i = if takes then i + 1 else i in
      let v = if takes || nb > 1 then set "extractvalue %s %s, %d" ty r i else r in
      if raw then set "bitcast double %s to i64" v
      else v
    in
    let hp = if takes && own then set "extractvalue %s %s, 0" ty r else hp in
    (hp, List.mapi part (parts kind))
  in
  let operands env =
    List.map2 (fun raw o -> if raw then numb env o else value env o) in
  let rec emit env hp reserved join c = match c with
    | Ret l              -> ret hp (operands env (parts f.res) l)
    | Yield l            ->
       let j = match join with Some j -> j | None -> assert false in
       let vs = operands env j.raws_join l in
       j.from <- (vs, hp, !block) :: j.from;
       pr "  br label %%%s\n" j.label
    | Tail c             ->
       let takes = match c.fn with Direct f -> has_hp f | _ -> true in
       if takes = own && c.res = f.res then
         let (c, _) = call f.name env hp c in
         let r = set "musttail call %s" c in
         pr "  ret %s %s\n" (result_type own f.res) r
       else
         let (hp, vs) = result env hp c in ret hp vs
    | Join(xs,c,d)       ->
       let j = { label = label (); raws_join = List.map snd xs; from = [] } in
       emit env hp false (Some j) c;
       if j.from <> [] then
         begin
           start j.label;
           let add (env, i) (x, raw) =
             let from = List.map (fun (vs,_,l) -> (List.nth vs i, l)) j.from in
             (M.add x (phi (if raw then "i64" else gc) from) env, i+1)
           in
           let (env, _) = List.fold_left add (env, 0) xs in
           let hp =
             if own then phi "ptr" (List.map (fun (_,h,l) -> (h,l)) j.from) else hp in
           emit env hp false join d
         end
    | If(l,d)            ->
       (* The branch with a recursive call is more likely, because the other one is only
          used once at the end. This is false if there are several calls: a binary tree
          has as many leaves as nodes. *)
       let calls c = depth_calls f.name c in
       let prof c = match (l, calls c, calls d) with
         | ([_], 1, 0) -> ", !prof !1"
         | ([_], 0, 1) -> ", !prof !2"
         | _           -> ""
       in
       let fn (t,c) =
         let t = test env t in
         let (l1, l2) = (label (), label ()) in
         pr "  br i1 %s, label %%%s, label %%%s%s\n" t l1 l2 (prof c);
         start l1; emit env hp false join c;
         start l2
       in
       List.iter fn l; emit env hp false join d
    | Switch(t,o,l)      ->
       let i = tag env t o in
       let l = List.map (fun (n,c) -> (n, label (), c)) l in
       let (cases, (_,default,_)) = match List.rev l with
         | d::l -> (List.rev l, d)
         | []   -> assert false
       in
       pr "  switch i64 %s, label %%%s [%s]\n" i default
         (String.concat " "
            (List.map (fun (n,l,_) -> Printf.sprintf "i64 %d, label %%%s" n l) cases));
       List.iter (fun (_,l,c) -> start l; emit env hp false join c) l
    | Abort s            ->
       pr "  call void @pml_abort(ptr %s) #1\n  unreachable\n" (str s)
    | Throw(k,o)         ->
       let k = raw (value env (Loc k)) in
       pr "  call void @pml_restore(ptr %s, ptr %s, ptr %s)\n  unreachable\n" hp k
         (raw (value env o))
    | Seq(i,c)           ->
       let next ?(hp=hp) ?(reserved=reserved) env = emit env hp reserved join c in
       let bind ?hp ?reserved x v = next ?hp ?reserved (M.add x v env) in
       (* The memory for a number of words that is only known by the program. *)
       let room hp nb =
         let size = set "shl i64 %s, 3" nb in
         let full = set "icmp ne i32 %s, 0"
                      (set "call i32 @pml_full(ptr %s, i64 %s) #1" hp size) in
         let hp = choose ~prof:", !prof !0" full "ptr"
                    (fun () -> set "call ptr @pml_collect(ptr %s, i64 %s)" hp size)
                    (fun () -> hp) in
         (hp, set "getelementptr ptr, ptr %s, i64 %s" hp nb)
       in
       (* The bits of an element whose representation is known. *)
       let elem_bits (a : Repr.array) l = match (a.elements, l) with
         | (Numbers _, [r])          -> numb env r
         | (Small _, [o])            -> atoms_index (value env o)
         | (Values, [o])             -> set "ptrtoint ptr %s to i64" (raw (value env o))
         | (Dynamic, [p;r])          ->
            let p = value env p in
            set "select i1 %s, i64 %s, i64 %s" (is_raw p) (numb env r)
              (set "ptrtoint ptr %s to i64" (raw p))
         | _                         -> assert false
       in
       let bits (a : Repr.array) = match a.elements with
         | Numbers k -> k.bits
         | Small n   -> n
         | _         -> 64
       in
       let first_elem (a : Repr.array) = if a.first then 2 else 1 in
       (* Write a field in a new block, at the address [v] of type [ty], and return the
          allocation pointer. *)
       let write (ty, v) hp i =
         let field_at i = set "getelementptr ptr, %s %s, i64 %s" ty v i in
         let at = set "getelementptr i64, %s %s, i64 -1" ty v in
         match i with
       | Fill(_,i,o)      ->
          let n = numb env o in
          pr "  store i64 %s, %s %s\n" n ty (field_at (string_of_int i));
          hp
       | Fill_small(_,i,s,o) ->
          let n = match s with
            | Repr.Number _ -> numb env o
            | Atoms _       -> atoms_index (value env o)
          in
          let n = set "and i64 %s, %d" n (1 lsl Repr.bits s - 1) in
          pr "  store i64 %s, %s %s\n"
            (set "or i64 %s, %s" (set "load i64, %s %s" ty at)
               (set "shl i64 %s, %d" n (32 + i))) ty at;
          hp
       | Fill_mixed(_,i,bit,p,r) ->
          (* the address is written as an integer: it must not be computed before a GC *)
          let p = value env p and n = numb env r in
          let is = is_raw p in
          let a = set "ptrtoint ptr %s to i64" (raw p) in
          pr "  store i64 %s, %s %s\n" (set "select i1 %s, i64 %s, i64 %s" is n a)
            ty (field_at (string_of_int i));
          let m = set "select i1 %s, i64 0, i64 %d" is (1 lsl (24 + bit)) in
          pr "  store i64 %s, %s %s\n"
            (set "or i64 %s, %s" (set "load i64, %s %s" ty at) m) ty at;
          hp
       | Pack(_,last,l) ->
          let bool c = set "zext i1 %s to i64" c in
          let select c a b = set "select i1 %s, i64 %s, i64 %s" c a b in
          let both a b = set "and i1 %s, %s" a b in
          let pack (h, nb) ((f : Repr.packed), p, r) =
            let p = value env p and r = numb env r in
            let a = int p in
            let number = set "icmp slt i64 %s, 0" a in
            let code = set "lshr i64 %s, 1" (set "sub i64 -3, %s" a) in
            let size = set "shl i64 8, %s" (set "and i64 %s, 3" (set "lshr i64 %s, 1" code)) in
            let small = both number (set "icmp ule i64 %s, %d" size f.room) in
            let index = set "lshr i64 %s, 1" a in
            let atom = both (set "trunc i64 %s to i1" a)
                         (set "icmp ult i64 %s, %d" index (1 lsl f.room)) in
            let inside = set "or i1 %s, %s" small atom in
            let q = set "and i64 %s, %d" (select small r index) (1 lsl f.room - 1) in
            let q = select inside (set "shl i64 %s, 4" q) "0" in
            let c = select atom "15"
                      (select small (set "or i64 %s, 8" code)
                         (select number (set "sub i64 %s, 1" code) "0")) in
            let h = set "or i64 %s, %s" h
                      (set "shl i64 %s, %d" (set "or i64 %s, %s" q c) (32 + f.bit)) in
            (* the address is written as an integer: it must not be computed before a GC *)
            let w = select number r (set "ptrtoint ptr %s to i64" (raw p)) in
            pr "  store i64 %s, %s %s\n" w ty (field_at (set "add i64 %s, %d" nb f.nb));
            let is_value = set "xor i1 %s, true" (set "or i1 %s, %s" number inside) in
            let h = set "or i64 %s, %s" h
                      (set "shl i64 %s, %s" (bool is_value) (set "add i64 %s, 24" nb)) in
            (h, set "add i64 %s, %s" nb (bool (set "xor i1 %s, true" inside)))
          in
          let (h, nb) = List.fold_left pack (set "load i64, %s %s" ty at, "0") l in
          let max = List.length l in
          (* a block is never empty *)
          let nb = match l with
            | (f,_,_)::_ when f.nb = 0 -> select (set "icmp eq i64 %s, 0" nb) "1" nb
            | _                        -> nb
          in
          let free = set "sub i64 %d, %s" max nb in
          let h = set "sub i64 %s, %s" h (set "shl i64 %s, 18" free) in
          pr "  store i64 %s, %s %s\n" h ty at;
          if not last then hp else
            set "getelementptr ptr, ptr %s, i64 %s" hp (set "sub i64 0, %s" free)
       | _ -> assert false
       in
       (* the fields are read after a possible GC, and given with their types *)
       let alloc x (n,m) kind fs =
         let hp =
           if reserved then hp else
             let size = 8 * (n + m + 1 + run c) in
             let full =
               set "icmp ne i32 %s, 0"
                 (set "call i32 @pml_full(ptr %s, i64 %d) #1" hp size) in
             choose ~prof:", !prof !0" full "ptr"
               (fun () -> set "call ptr @pml_collect(ptr %s, i64 %d)" hp size)
               (fun () -> hp)
         in
         let fs = List.map (fun (i,f) -> (i, f ())) fs in
         pr "  store i64 %d, ptr %s\n" (word (n,m) kind) hp;
         let p = set "getelementptr ptr, ptr %s, i64 1" hp in
         List.iter (fun (i,v) ->
           pr "  store %s, ptr %s\n" v (set "getelementptr ptr, ptr %s, i64 %d" p i)) fs;
         let hp = set "getelementptr ptr, ptr %s, i64 %d" hp (n + m + 1) in
         (* the other fields are written before [of_raw]: LLVM does not know that its
            result is the same address, and would write the header several times *)
         let rec fields hp c = match c with
           | Seq((Fill(y,_,_) | Fill_small(y,_,_,_) | Fill_mixed(y,_,_,_,_) | Pack(y,_,_))
                 as i, c) when y = x && not (List.mem (Loc x) (written i)) ->
              fields (write ("ptr", p) hp i) c
           | _ -> (hp, c)
         in
         let (hp, c) = fields hp c in
         let p = of_raw p in
         emit (M.add x p env) hp true join c
       in
       match i with
       | Move(x,o)    -> bind x (value env o)
       | Load(x,o,i)  -> bind x (load (value env o) i)
       | Dyn(x,o,i)   ->
          let v = value env o in
          let size = set "and i64 %s, 1023" (set "lshr i64 %s, 8" (header v)) in
          bind x (set "load %s, %s %s" gc gc (field v (set "urem i64 %d, %s" i size)))
       | Arg(x,o)     ->
          let v = value env o in
          bind x (choose (atomic v) gc (fun () -> "null") (fun () -> load v 0))
       | Store(x,i,o) ->
          let v = value env o in
          let p = field (value env (Loc x)) (string_of_int i) in
          pr "  store %s %s, %s %s\n" gc v gc p; next env
       | Print s      ->
          pr "  call void @pml_print(ptr %s) #1\n" (str s); next ~reserved:false env
       | Tick(x,z,s) ->
          let z = raw (value env z) in
          let v = set "call ptr @pml_tick(ptr %s, ptr %s) #1" z (raw (value env s)) in
          bind ~reserved:false x (of_raw v)
       | Lazy(x,o)    ->
          let r = raw (value env o) in
          pr "  call void @pml_set_lazy(ptr %s, ptr %s) #1\n"
            (raw (value env (Loc x))) r;
          next ~reserved:false env
       | Value(x,o)   ->
          bind x (of_raw (set "call ptr @pml_result(ptr %s) #1" (raw (value env o))))
       | Start x      ->
          pr "  call void @pml_start_lazy(ptr %s) #1\n" (raw (value env (Loc x)));
          next env
       | Spawn x      ->
          pr "  call void @pml_spawn(ptr %s) #1\n" (raw (value env (Loc x))); next env
       | Call(x,cl)   ->
          let (hp, vs) = result env hp cl in
          let env = List.fold_left2 (fun env x v -> M.add x v env) env x vs in
          next ~hp ~reserved:false env
       | Last(x,o)  ->
          bind x (of_raw (set "call ptr @pml_last(ptr %s) #1" (raw (value env o))))
       | Write(x,o,fs) ->
          let fs = List.map (fun (i,o) -> (i, raw (value env o))) fs in
          let v = value env o in
          List.iter (fun (i,r) ->
            pr "  call void @pml_write(ptr %s, i64 %d, ptr %s) #1\n" (raw v) i r) fs;
          bind ~reserved:false x v
       | Alloc(x,n,kind,fs) ->
          alloc x n kind (List.map (fun (i,o) -> (i, fun () -> gc ^ " " ^ value env o)) fs)
       | Box(x,o)   -> alloc x (0,1) Number [(0, fun () -> "i64 " ^ numb env o)]
       | Unbox(x,o,i)   ->
          bind x (set "load i64, %s %s" gc (field (value env o) (string_of_int i)))
       | Dyn_raw(x,o,i) ->
          let v = value env o in
          let h = header v in
          let nb = set "and i64 %s, 1023" (set "lshr i64 %s, 8" h) in
          let raws = set "and i64 %s, 63" (set "lshr i64 %s, 18" h) in
          let i = set "add i64 %s, %s" nb (set "urem i64 %d, %s" i raws) in
          bind x (set "load i64, %s %s" gc (field v i))
       | Arg_raw(x,o)   ->
          let v = value env o in
          let read () = set "load i64, %s %s" gc v in
          bind x (choose (atomic v) "i64" (fun () -> "0") read)
       | Fill(x,_,_) | Fill_small(x,_,_,_) | Fill_mixed(x,_,_,_,_) | Pack(x,_,_) ->
          let hp = write (gc, value env (Loc x)) hp i in next ~hp env
       | Load_mixed(x,y,o,i,bit,k,atomic_) ->
          let v = value env o in
          let read () =
            let b = set "and i64 %s, %d" (header v) (1 lsl (24 + bit)) in
            choose (set "icmp ne i64 %s, 0" b) gc (fun () -> load v i)
              (fun () -> llvm_const (CMark k))
          in
          let number () =
            set "load i64, %s %s" gc (field v (string_of_int i)) in
          if not atomic_ then
            let p = read () in next (M.add x p (M.add y (number ()) env))
          else
            let p = choose (atomic v) gc (fun () -> "null") read in
            let n = choose (atomic v) "i64" (fun () -> "0") number in
            next (M.add x p (M.add y n env))
       | Load_packed(x,y,o,{rank;bit;room;nb}) ->
          let v = value env o in
          let h = header v in
          let first = 32 + bit in
          let code = set "and i64 %s, 7" (set "lshr i64 %s, %d" h first) in
          let mark code =
            set "inttoptr i64 %s to %s"
              (set "sub i64 -3, %s" (set "shl i64 %s, 1" code)) gc in
          let (l1, l2, l3, l4, l5) = (label (), label (), label (), label (), label ()) in
          pr "  br i1 %s, label %%%s, label %%%s\n"
            (set "trunc i64 %s to i1" (set "lshr i64 %s, %d" h (first + 3))) l1 l2;
          (* in the header: a constructor, or a small integer *)
          start l1;
          let q = set "and i64 %s, %d" (set "lshr i64 %s, %d" h (first + 4)) (1 lsl room - 1) in
          let atom = set "icmp eq i64 %s, 7" code in
          let a = set "inttoptr i64 %s to %s" (set "or i64 %s, 1" (set "shl i64 %s, 1" q)) gc in
          let p1 = set "select i1 %s, %s %s, %s %s" atom gc a gc (mark code) in
          let s = set "sub i64 64, %s" (set "shl i64 8, %s" (set "lshr i64 %s, 1" code)) in
          let s = set "and i64 %s, 63" s in
          let n = set "shl i64 %s, %s" q s in
          let n1 = set "select i1 %s, i64 %s, i64 %s" (set "trunc i64 %s to i1" code)
                     (set "ashr i64 %s, %s" n s) (set "lshr i64 %s, %s" n s) in
          pr "  br label %%%s\n" l3;
          (* in a word: its position depends on the packed field which is before *)
          start l2;
          let i = if rank = 0 then string_of_int nb else
                    let before = first - rank * (room + 4) + 3 in
                    let b = set "and i64 %s, 1" (set "lshr i64 %s, %d" h before) in
                    set "sub i64 %d, %s" (nb + 1) b in
          let f = field v i in
          pr "  br i1 %s, label %%%s, label %%%s\n" (set "icmp eq i64 %s, 0" code) l4 l5;
          start l4;
          let p2 = set "load %s, %s %s" gc gc f in
          pr "  br label %%%s\n" l3;
          start l5;
          let n3 = set "load i64, %s %s" gc f in
          let p3 = mark (set "add i64 %s, 1" code) in
          pr "  br label %%%s\n" l3;
          start l3;
          let p = phi gc [(p1,l1); (p2,l4); (p3,l5)] in
          let n = phi "i64" [(n1,l1); ("0",l4); (n3,l5)] in
          next (M.add x p (M.add y n env))
       | Load_small(x,o,i,s,atomic_) ->
          let v = value env o in
          let read () = match s with
            | Repr.Number k ->
               let n = set "lshr i64 %s, %d" (header v) (32 + i) in
               let n = set "trunc i64 %s to i%d" n k.bits in
               set "%s i%d %s to i64" (if k.signed then "sext" else "zext") k.bits n
            | Atoms n       ->
               let c = set "lshr i64 %s, %d" (header v) (31 + i) in
               let c = set "or i64 %s, 1" (set "and i64 %s, %d" c (2 * (1 lsl n - 1))) in
               set "inttoptr i64 %s to %s" c gc
          in
          let (ty, none) = match s with Number _ -> ("i64", "0") | Atoms _ -> (gc, "null") in
          bind x (if atomic_ then choose (atomic v) ty (fun () -> none) read else read ())
       | Size(x,k,a,b)  ->
          let (a, b) = (numb env a, numb env b) in
          let c = set "icmp %s i64 %s, %s" (if k.signed then "sgt" else "ugt") a b in
          let n = set "add i64 %s, 1" (set "sub i64 %s, %s" b a) in
          (* all the indexes: this is too much, and not 0 *)
          let n = set "select i1 %s, i64 -1, i64 %s" (set "icmp eq i64 %s, 0" n) n in
          bind x (set "select i1 %s, i64 0, i64 %s" c n)
       | New_array(x,a,k,n,first,l) ->
          let n = numb env n in
          let (repr, bits, values) = match (a.elements, l) with
            | (Dynamic, Like t) ->
               let h = header (value env t) in
               let r = set "and i64 %s, 15" (set "lshr i64 %s, 12" h) in
               let is = set "icmp eq i64 %s, 0" r in
               let b = set "shl i64 8, %s"
                         (set "lshr i64 %s, 1" (set "sub i64 %s, 1" r)) in
               (r, set "select i1 %s, i64 64, i64 %s" is b, set "zext i1 %s to i64" is)
            | (Dynamic, Element(p::_)) ->
               let r = set "call i64 @pml_repr(ptr %s) #1" (raw (value env p)) in
               let is = set "icmp eq i64 %s, 0" r in
               let b = set "shl i64 8, %s"
                         (set "lshr i64 %s, 1" (set "sub i64 %s, 1" r)) in
               (r, set "select i1 %s, i64 64, i64 %s" is b, set "zext i1 %s to i64" is)
            | (Numbers k, _)  -> (string_of_int (Repr.code k + 1), string_of_int k.bits, "0")
            | (Small n, _)    -> ("0", string_of_int n, "0")
            | _               -> ("0", "64", "1")
          in
          let size = set "call i64 @pml_array_size(i64 %s, i64 %s, i64 %d) #1"
                       n bits (first_elem a) in
          let (at, next_hp) =
            if a.view then ("null", hp) else
              room hp (set "call i64 @pml_minor_size(i64 %s) #1" size) in
          let flags = set "or i64 %s, %d" (set "shl i64 %s, 12" repr)
                        (if a.first then 512 else 0) in
          let flags = set "or i64 %s, %s" flags (set "shl i64 %s, 8" values) in
          let index = match k with
            | Index k      -> string_of_int (Repr.code k + 1)
            | Same_index t -> set "call i64 @pml_index(ptr %s) #1" (raw (value env t))
          in
          let flags = set "or i64 %s, %s" flags (set "shl i64 %s, 16" index) in
          let t =
            set "call ptr @pml_new_array(ptr %s, i64 %s, i64 %s, i64 %s, i64 %s) #1"
              at size flags n (numb env first) in
          (match l with
           | Element l ->
              pr "  call void @pml_fill(ptr %s, i64 %d, i64 %s, i64 %s, i64 %s) #1\n"
                t (first_elem a) n bits (elem_bits a l)
           | Like _
           | Nothing  -> ());
          next ~hp:next_hp ~reserved:false (M.add x (of_raw t) env)
       | Copy_array(x,o) ->
          let nb = set "call i64 @pml_copy_size(ptr %s) #1" (raw (value env o)) in
          let (hp, next_hp) = room hp (set "call i64 @pml_minor_size(i64 %s) #1" nb) in
          let t = set "call ptr @pml_copy(ptr %s, ptr %s) #1" hp (raw (value env o)) in
          next ~hp:next_hp ~reserved:false (M.add x (of_raw t) env)
       | Length(x,o)    -> bind x (set "load i64, %s %s, !tbaa !7" gc (value env o))
       | Index_mark(x,o) ->
          next (M.add x (of_raw (set "call ptr @pml_index_mark(ptr %s) #1"
                                   (raw (value env o)))) env)
       | First(x,o)     ->
          bind x (set "load i64, %s %s, !tbaa !7" gc (field (value env o) "1"))
       | View(x,o,i)    ->
          let ty = if i = 0 then gc else "i64" in
          bind x (set "load %s, %s %s, !tbaa !7" ty gc (field (value env o) (string_of_int i)))
       | Cut(x,k,n,first,m) ->
          let (n, first, m) = (numb env n, numb env first, numb env m) in
          let c = set "sub i64 %s, %s" m first in
          let c = set "select i1 %s, i64 %s, i64 %s" (set "icmp ult i64 %s, %s" c n) c n in
          let before = set "icmp %s i64 %s, %s" (if k.signed then "sle" else "ule") m first in
          bind x (set "select i1 %s, i64 0, i64 %s" before c)
       | Copy_view(x,a,l) | Join_views(x,a,l) ->
          let rec args l = match l with
            | t::n::first::l ->
               Printf.sprintf "ptr %s, i64 %s, i64 %s" (raw (value env t)) (numb env n)
                 (numb env first) :: args l
            | _              -> [Printf.sprintf "i64 %d" (bits a)]
          in
          let fn = match i with Copy_view _ -> "copy_view" | _ -> "join" in
          let t = set "call ptr @pml_%s(%s) #1" fn (String.concat ", " (args l)) in
          bind x (of_raw t)
       | Get_elem(xs,a,t,i) ->
          let t = value env t and i = numb env i in
          let data = field t (string_of_int (first_elem a)) in
          (match (a.elements, xs) with
           | (Numbers k, [x])  ->
              let p = set "getelementptr i%d, %s %s, i64 %s" k.bits gc data i in
              let n = set "load i%d, %s %s, !tbaa !8" k.bits gc p in
              bind x (if k.bits = 64 then n else
                        set "%s i%d %s to i64" (if k.signed then "sext" else "zext") k.bits n)
           | (Small n, [x])    ->
              let b = set "mul i64 %s, %d" i n in
              let p = set "getelementptr i8, %s %s, i64 %s" gc data
                        (set "lshr i64 %s, 3" b) in
              let c = set "zext i8 %s to i64" (set "load i8, %s %s" gc p) in
              let c = set "lshr i64 %s, %s" c (set "and i64 %s, 7" b) in
              let c = set "and i64 %s, %d" c (1 lsl n - 1) in
              bind x (set "inttoptr i64 %s to %s"
                        (set "or i64 %s, 1" (set "shl i64 %s, 1" c)) gc)
           | (Values, [x])     ->
              bind x (set "load %s, %s %s" gc gc (field data i))
           | (Dynamic, [x;y])  ->
              let r = set "call { ptr, i64 } @pml_get(ptr %s, i64 %s) #1" (raw t) i in
              let p = of_raw (set "extractvalue { ptr, i64 } %s, 0" r) in
              let n = set "extractvalue { ptr, i64 } %s, 1" r in
              next (M.add x p (M.add y n env))
           | _                 -> assert false)
       | Put_elem(t,a,i,l) ->
          let t = value env t and i = numb env i in
          (match (a.elements, l) with
           | (Values, [o])    ->
              pr "  call void @pml_put_value(ptr %s, i64 %s, ptr %s) #1\n" (raw t)
                (set "add i64 %s, %d" i (first_elem a)) (raw (value env o))
           | (Dynamic, [p;r]) ->
              pr "  call void @pml_put(ptr %s, i64 %s, ptr %s, i64 %s) #1\n" (raw t) i
                (raw (value env p)) (numb env r)
           | (Numbers k, [r]) ->
              let data = field t (string_of_int (first_elem a)) in
              let p = set "getelementptr i%d, %s %s, i64 %s" k.bits gc data i in
              let n = numb env r in
              let n = if k.bits = 64 then n else set "trunc i64 %s to i%d" n k.bits in
              pr "  store i%d %s, %s %s, !tbaa !8\n" k.bits n gc p
           | _                ->
              let n = elem_bits a l in
              pr "  call void @pml_put_raw(ptr %s, i64 %d, i64 %s, i64 %d, i64 %s) #1\n"
                (raw t) (first_elem a) i (bits a) n);
          next env
       | Fit(x,y,t,p,r) ->
          let t0 = value env t and p0 = value env p in
          let nb = set "call i64 @pml_fit_size(ptr %s, ptr %s) #1" (raw t0) (raw p0) in
          let (l1, l2) = (label (), label ()) in
          let l0 = !block in
          pr "  br i1 %s, label %%%s, label %%%s, !prof !3\n"
            (set "icmp eq i64 %s, 0" nb) l2 l1;
          start l1;
          let (hp1, hp2) = room hp nb in
          pr "  call void @pml_fit(ptr %s, ptr %s, ptr %s, i64 %s) #1\n" hp1
            (raw (value env t)) (raw (value env p)) (numb env r);
          let t1 = of_raw (set "call ptr @pml_fit_array() #1") in
          let p1 = of_raw (set "call ptr @pml_fit_element() #1") in
          let b = !block in
          pr "  br label %%%s\n" l2;
          start l2;
          let u = phi gc [(t0,l0); (t1,b)] in
          let q = phi gc [(p0,l0); (p1,b)] in
          let hp = phi "ptr" [(hp,l0); (hp2,b)] in
          next ~hp ~reserved:false (M.add x u (M.add y q env))
       | Open(x,y,o)    ->
          let v = value env o in
          let atom = set "or i1 %s, %s" (atomic v) (set "icmp eq %s %s, null" gc v) in
          let boxed = choose atom "i1" (fun () -> "false")
                        (fun () -> set "icmp ne i64 %s, 0" (set "and i64 %s, %d" (header v) boxed_flag)) in
          let n = choose boxed "i64" (fun () -> set "load i64, %s %s" gc v) (fun () -> "0") in
          let p = set "select i1 %s, %s %s, %s %s" boxed gc (llvm_const (CMark Prim.u64)) gc v in
          next (M.add x p (M.add y n env))
       | Prim(x,k,o,os,res) ->
          let v = llvm_prim (fun s -> set "%s" s) k o (List.map (numb env) os) in
          bind x (match res with
            | None       -> v
            | Some (t,f) ->
               let (t, f) = (value env t, value env f) in
               set "select i1 %s, %s %s, %s %s" v gc t gc f)
  in
  let ps = f.params @ (if f.env then ["env"] else []) in
  let (args, start) = get_args b ps f.raws in
  let args = if own then "ptr %hp" :: args else args in
  pr "; %s\ndefine internal %s @%s(%s) %s#%d gc \"statepoint-example\" {\nentry:\n"
    f.where (result_type own f.res) name (String.concat ", " args)
    (if name = f.name then "" else "alwaysinline ") (if allocates f.name then 0 else 1);
  start ();
  let env = List.fold_left (fun env x -> M.add x ("%" ^ x) env) M.empty (ps @ f.raws) in
  emit env (if own then "%hp" else "null") false None (sink allocates f.code);
  pr "}\n\n"

(** Print the whole program: functions, and definitions of the global variables in their
    order. *)
let llvm_program allocates has_hp is_used parallel index_bits nums funs main ch =
  let b = Buffer.create 100000 in
  let data = Buffer.create 10000 in
  let pr fmt = Printf.bprintf b fmt in
  let str s =
    let name = Printf.sprintf "@str.%d" (new_id ()) in
    let c = Buffer.create 100 in
    String.iter (fun x -> Printf.bprintf c "\\%02X" (Char.code x)) s;
    Printf.bprintf data "%s = private constant [%d x i8] c\"%s\\00\"\n" name
      (String.length s + 1) (Buffer.contents c);
    name
  in
  let print f =
    let n = copies f in
    let name i = if i = 0 || i > n then f.name else Printf.sprintf "%s.copy%d" f.name i in
    for i = 0 to n do print_llvm allocates has_hp parallel index_bits str b f (name i) (name (i + 1)) done;
    if is_used f then
      let code =
        if f.env then f.name else
          begin
            let list l = String.concat ", " l in
            let (args, start) = get_args b (f.params @ ["env"]) f.raws in
            let ty = result_type true f.res in
            pr "define internal %s @%s_env(%s) #%d gc \"statepoint-example\" {\n"
              ty f.name (list ("ptr %hp" :: args))
              (if allocates f.name then 0 else 1);
            start ();
            let args = with_raws (pass_args b (List.map ((^) "%") f.params))
                         (List.map (Printf.sprintf "double %%%s.d") f.raws) in
            if has_hp f.name then
              pr "  %%r = musttail call %s @%s(%s)\n  ret %s %%r\n}\n\n"
                ty f.name (list ("ptr %hp" :: args)) ty
            else
              begin
                let v = result_type false f.res in
                pr "  %%v = call %s @%s(%s) #1\n" v f.name (list args);
                pr "  %%r0 = insertvalue %s undef, ptr %%hp, 0\n" ty;
                let mixed = f.res = Repr.Mixed in
                let add i raw =
                  let t = if raw then "double" else gc in
                  if mixed then pr "  %%p%d = extractvalue %s %%v, %d\n" i v i;
                  pr "  %%r%d = insertvalue %s %%r%d, %s %s, %d\n" (i+1) ty i t
                    (if mixed then Printf.sprintf "%%p%d" i else "%v") (i+1)
                in
                List.iteri add (parts f.res);
                pr "  ret %s %%r%d\n}\n\n" ty (List.length (parts f.res))
              end;
            f.name ^ "_env"
          end
      in
      let n = if f.lazy_ <> NoLz then 3 else 1 in
      let slots = if n = 3 then ", ptr null, ptr null" else "" in
      Printf.bprintf data "@%s_clos = internal global { i64, ptr%s } { i64 %d, ptr @%s%s }\n"
        f.name (if n = 3 then ", ptr, ptr" else "") (word (0,n) Static) code slots
  in
  let num n =
    Printf.bprintf data "@num.%Lu = private constant { i64, i64 } { i64 %d, i64 %Ld }\n"
      n (word (0,1) Static lor boxed_flag) n
  in
  List.iter num nums;
  List.iter print funs;
  let global e = match e with
    | CGlob(f,x) -> Printf.sprintf "@%s.%s" f x
    | _          -> assert false
  in
  pr "define void @pml_main(ptr %%hp0) noinline #0 gc \"statepoint-example\" {\n";
  let hp = ref "%hp0" in
  let none = String.concat ", " (with_raws (pass_args b []) []) in
  let fn (e, name) =
    let i = new_id () in
    let g = global e in
    Printf.bprintf data "%s = internal global %s null\n" g gc;
    pr "  call void @pml_add_static(ptr %s) #1\n" g;
    if has_hp name then
      begin
        pr "  %%r.%d = call { ptr, ptr addrspace(1) } @%s(ptr %s, %s)\n" i name !hp
          none;
        pr "  %%v.%d = extractvalue { ptr, ptr addrspace(1) } %%r.%d, 1\n" i i;
        pr "  %%hp.%d = extractvalue { ptr, ptr addrspace(1) } %%r.%d, 0\n" i i;
        hp := Printf.sprintf "%%hp.%d" i
      end
    else pr "  %%v.%d = call %s @%s(%s) #1\n" i gc name none;
    pr "  %%p.%d = call ptr @raw(%s %%v.%d) #1\n" i gc i;
    pr "  %%q.%d = call ptr @pml_global(ptr %%p.%d) #1\n" i i;
    pr "  %%w.%d = call %s @val(ptr %%q.%d) #1\n" i gc i;
    pr "  store %s %%w.%d, ptr %s\n" gc i g
  in
  List.iter fn main;
  pr "  ret void\n}\n";
  Printf.fprintf ch "; %s\n" (if parallel then "PARALLEL" else "");
  output_string ch prelude;
  Buffer.output_buffer ch data; output_char ch '\n';
  Buffer.output_buffer ch b

(** {5 Records written in the block of an old one} *)

let position_of k =
  let (fn, p) = position (match k with Flow.Rec l | Flow.App(l,_) -> l | _ -> ("",0,0)) in
  Printf.sprintf "%s:%s" fn p

(** Number of bits for the index of a constructor. *)
let index_bits info =
  Repr.width (Layout.M.fold (fun _ i n -> max i n) info.layout.constrs 0)

let representation info =
  let links = List.concat_map (fun k -> List.map (fun u -> (k,u)) (info.users k))
                (nodes info.live.nodes) in
  let repr = Repr.compute info (calls info) links [] in
  let constrs = constrs info in
  (* the constructors with the records which are in their blocks *)
  let tagged = Hashtbl.create 101 in
  let add k arg = match (k, arg) with
    | (Flow.Con(_,c), Some(Rec(r,_))) when constrs.tagged k && constrs.merged k c ->
       Hashtbl.replace tagged r ()
    | _ -> ()
  in
  Hashtbl.iter add info.cons;
  let index k = match k with
    | Flow.Rec _ -> if Hashtbl.mem tagged k then index_bits info else 0
    | _          -> if constrs.tagged k then index_bits info else 0
  in
  let changed = List.filter_map (function (Rec(k,_),_) -> Some k | _ -> None)
                  !(info.updates) in
  let wide = List.filter_map (function
    | (k, Flow.Prj(_,l)) when List.mem k changed -> Some l
    | _                                          -> None) links in
  (constrs, repr, Repr.blocks info links repr index wide)

let analyse ~all info =
  let (constrs, _, blocks) = representation info in
  (* the header of an old block cannot change *)
  let check (c, r) = match r with
    | Temporal.Reuse {changes; _}
         when List.exists (fun i -> match blocks.Repr.position c.Temporal.node i with
                                    | At_mixed _ | At_small _ | At_packed _ -> true
                                    | _ -> false) changes ->
       (c, Temporal.Refused("a field is in the header of the block", None))
    | _ -> (c, r)
  in
  let block k con : Temporal.block =
    let index = match con with
      | Some (c,n,s) when constrs.tagged c && constrs.merged c s -> Some n
      | _                                                        -> None
    in
    { size = blocks.sizes k; index }
  in
  List.map check (Temporal.analyse ~all info (calls info) block)

let reason : string * Temporal.why option -> string = fun (s, w) -> match w with
  | None       -> s
  | Some (u,q) ->
     let p = position_of (Flow.Rec q) in
     let from = if q = ("",0,0) then "" else ", from " ^ p in
     if s = Temporal.thread then "another thread may see it"
     else if Temporal.is_write s then "it is written again at " ^ p
     else if Temporal.is_elements s then
       Printf.sprintf "the array given at %s is read after%s" (position_of (Flow.Rec u)) from
     else Printf.sprintf "%s is read after%s" s from

(** The old variable and the positions which change, for the accepted records. *)
let reuses results =
  let tbl = Hashtbl.create 101 in
  let arrays = ref [] in
  let fn ((c : Temporal.construction), r) = match r with
    | Temporal.Reuse r when c.block = Temporal.array -> arrays := (c.value, r) :: !arrays
    | Temporal.Reuse r -> Hashtbl.add tbl c.node (c.value, r)
    | _                -> ()
  in
  List.iter fn results;
  function
  | Rec(k,_) as v -> List.assq_opt v (Hashtbl.find_all tbl k)
  | Var _ as v    -> List.assq_opt v !arrays
  | _             -> None

(** The program is refused if an update is not possible. *)
let updates info =
  if !(info.updates) = [] then (fun _ -> None) else
    let results = analyse ~all:false info in
    let error (c, r) = match r with
      | Temporal.Refused(s,w) ->
         Output.err_msg "%s: no update, %s." (position_of c.Temporal.node) (reason (s,w));
         true
      | _                     -> false
    in
    if List.mem true (List.map error results) then exit 1;
    reuses results

(** {5 From terms to low level code} *)

(** What to do with the result of a term. *)
type cont =
  | Return of Repr.kind
  | Result of Repr.kind                    (** of a [Join] *)
  | Bind of string option * Repr.kind * (op -> code)
  (** possible name of the variable *)

let print : info -> out_channel -> unit = fun info ch ->
  let files = files info in
  List.iter (fun (_,defs) ->
    List.iter (fun g -> g.gconst <- find_const g.gterm) defs) files;
  let used = used_vars files in
  let update = updates info in
  let { arity; known } = calls info in
  let temp () = Printf.sprintf "t_%d" (new_id ()) in
  let (constrs, repr, blocks) = representation info in
  (* functions already translated, and constant closures that are used *)
  let done_ = Hashtbl.create 101 in
  let funs = ref [] in
  let closures = Hashtbl.create 101 in
  (* true if there is a block in scope whose fields are not known yet *)
  let filling = ref false in
  (* the blocks built by the current function, with their raw integers *)
  let boxed = ref M.empty in
  (* the raw integers of the variables with two registers *)
  let mixed = ref M.empty in
  let const c = Hashtbl.replace closures c (); Cst c in
  (* Is the closure useless for a direct call ? *)
  let direct l = l.laz = NoLz && closed l in
  let name k = match k with Bind(Some x,_,_) -> x | _ -> temp () in
  let rec valu ?x v (k : op -> code) : code =
    let x () = match x with Some x -> x | None -> temp () in
    match v with
    | Var y           ->
       k (match y.const with Some c -> const c | None -> Loc (vname y))
    | Glob g          ->
       let o = const (glob_expr g) in
       (match (o, repr.glob g) with
        | (Cst (CGlob _), (Raw _ | Mixed as kind)) ->
           let x = x () in open_ kind x o (fun () -> k (Loc x))
        | _                                      -> k o)
    | Unit            -> k (Cst CUnit)
    | Num(kd,n)       -> k (const (CNum(kd,n)))
    | Con(_,n,None)   -> k (Cst (CAtom n))
    | Con(c,n,Some v) ->
       let n = if constrs.tagged c then n else 0 in
       (match (v, c) with
        | (Rec(r,fs), Flow.Con(_,s)) when constrs.merged c s ->
           record (x ()) v r n fs k
        | _ -> let (size, p) = con_arg c in block (x ()) n size [(p,v)] k)
    | Rec(r,fs)       -> record (x ()) v r 0 fs k
    | Tab(i,kd,n,l)   -> literal (x ()) (repr.array i) kd n l k
    | Lam l           -> closure (x ()) (arity l.node) l k

  (* Size and position for the argument of a constructor which is not a merged record. *)
  and con_arg c = match c with Flow.Con(_,s) -> blocks.arg c s | _ -> ((1,0), At_value 0)

  and record x v r index fs k =
    let place = List.map (fun (i,v) -> (blocks.position r i, v)) in
    match update v with
    | None                  -> block x index (blocks.sizes r) (place fs) k
    | Some { old; changes } ->
       let fs = List.filter (fun (i,_) -> List.mem i changes) fs in
       fields (place fs) (fun fs others ->
         valu (Var old) (fun o -> Seq(Write(x, o, fs), fill x others (k (Loc x)))))

  (* The fields are computed before the allocation, except in [fix]. *)
  and block x index size fs k =
    fields fs (fun fs others ->
      Seq(Alloc(x, size, Values index, holes size fs), fill ~last:true x others (k (Loc x))))

  (* Compute the values, and the other fields. *)
  and fields fs k =
    let rec fn fs vals others = match fs with
      | []         -> k (List.rev vals) (List.rev others)
      | (p,o)::fs  ->
         match (p : Repr.position) with
         | At_value i -> close o (fun o -> fn fs ((i,o)::vals) others)
         | _          -> give (kind_at p) o (fun l -> fn fs vals ((p,l)::others))
    in
    values (List.map snd fs) (fun os -> fn (List.combine (List.map fst fs) os) [] [])

  and kind_at p : Repr.kind = match (p : Repr.position) with
    | At_value _ -> Word
    | At_mixed _ -> Mixed
    | At_packed _ -> Mixed
    | At_small(_, Number k) -> Raw k
    | At_small(_, Atoms _)  -> Word
    | At_raw _   -> Raw Prim.u64

  and fill ?(last=false) x others c =
    let (packs, others) = List.partition (fun (p,_) ->
      match (p : Repr.position) with At_packed _ -> true | _ -> false) others in
    let pack (p,l) = match ((p : Repr.position), l) with
      | (At_packed p, [v;r]) -> (p,v,r)
      | _                    -> assert false
    in
    let packs = List.sort (fun (p,_,_) (q,_,_) -> compare p.Repr.rank q.Repr.rank)
                  (List.map pack packs) in
    let c = if packs = [] then c else Seq(Pack(x,last,packs), c) in
    let fn (p,l) c = match ((p : Repr.position), l) with
      | (At_raw i      , [r])   -> Seq(Fill(x,i,r), c)
      | (At_mixed(i,b) , [p;r]) -> Seq(Fill_mixed(x,i,b,p,r), c)
      | (At_small(i,s) , [o])   -> Seq(Fill_small(x,i,s,o), c)
      | _                       -> assert false
    in
    List.fold_right fn others c

  and holes (nb,_) fs =
    let fn i = not (List.mem_assoc i fs) in
    let hs = List.filter fn (List.init nb (fun i -> i)) in
    fs @ List.map (fun i -> (i, Cst CUnit)) hs

  and return k o = match k with
    | Return kind -> give kind o (fun l -> Ret l)
    | Result kind -> give kind o (fun l -> Yield l)
    | Bind(_,_,f) -> f o

  (* The operands to give a value with this kind. *)
  and give kind o (k : op list -> code) = match (kind : Repr.kind) with
    | Word  -> close o (fun o -> k [o])
    | Raw _ -> numbers [o] k
    | Mixed ->
       match o with
       | Cst (CNum(kd,_))           -> k [Cst (CMark kd); o]
       | Loc x when M.mem x !boxed  ->
          let (kd, r) = M.find x !boxed in k [Cst (CMark kd); r]
       | Loc x when M.mem x !mixed  -> k [o; M.find x !mixed]
       | _                          -> k [o; Cst CUnit]

  (* Put the integer in a block, if there is one. *)
  and close o k = match o with
    | Loc x when M.mem x !mixed ->
       if !filling then (Output.err_msg "Too many fields in a recursive value."; exit 1);
       let (y, z) = (temp (), temp ()) in
       let box = Seq(Box(z, M.find x !mixed), Yield [Loc z]) in
       Join([(y,false)], If([(Is_raw o, box)], Yield [o]), k (Loc y))
    | _                         -> k o

  (* Names of the registers for a variable [x] of this kind, which is given as [conv]
     says, and what is after in the code, where we can use [x]. *)
  and receive conv kind x = match ((conv : Repr.kind), (kind : Repr.kind)) with
    | (Word , Word)  -> ([(x, false)], fun k -> k ())
    | (Word , _)     -> let y = temp () in ([(y, false)], fun k -> open_ kind x (Loc y) k)
    | (Raw kd, _)    -> let r = temp () in ([(r, true)], fun k -> box kd x r k)
    | (Mixed, Word)  -> ([(x, false); (temp (), true)], fun k -> k ())
    | (Mixed, Raw kd) ->
       let r = temp () in ([(temp (), false); (r, true)], fun k -> box kd x r k)
    | (Mixed, Mixed) ->
       let r = temp () in
       ([(x, false); (r, true)], fun k -> mixed := M.add x (Loc r) !mixed; k ())

  (* The variable [x] is the value [o], where the integers are in blocks. *)
  and open_ kind x o k = match (kind : Repr.kind) with
    | Word  -> Seq(Move(x,o), k ())
    | Raw kd -> let r = temp () in Seq(Unbox(r,o,0), box kd x r k)
    | Mixed ->
       let r = temp () in
       mixed := M.add x (Loc r) !mixed; Seq(Open(x,r,o), k ())

  (* The variable [x] is a field. *)
  and read ?(atomic=false) kind x o p k = match (p : Repr.position) with
    | At_value i  when kind = Repr.Word && atomic -> assert (i = 0); Seq(Arg(x,o), k ())
    | At_value i  when kind = Repr.Word           -> Seq(Load(x,o,i), k ())
    | At_value i  -> let y = temp () in Seq(Load(y,o,i), open_ kind x (Loc y) k)
    | At_raw i    ->
       let r = temp () in
       Seq((if atomic then Arg_raw(r,o) else Unbox(r,o,i)), box (integer kind) x r k)
    | At_small(i, (Number kd as s)) ->
       let r = temp () in Seq(Load_small(r,o,i,s,atomic), box kd x r k)
    | At_small(i,s) -> Seq(Load_small(x,o,i,s,atomic), k ())
    | At_mixed(i,b) ->
       let r = temp () in
       mixed := M.add x (Loc r) !mixed; Seq(Load_mixed(x,r,o,i,b,Prim.u64,atomic), k ())
    | At_packed p   ->
       let r = temp () in
       mixed := M.add x (Loc r) !mixed; Seq(Load_packed(x,r,o,p), k ())

  (* The integers of 64 bits include the other ones. *)
  and integer kind = match (kind : Repr.kind) with Raw kd -> kd | _ -> Prim.u64

  (* A value for a raw integer that has just been read. *)
  and box kd x r k = boxed := M.add x (kd, Loc r) !boxed; Seq(Box(x, Loc r), k ())

  and values vs k = match vs with
    | []    -> k []
    | v::vs -> valu v (fun o -> values vs (fun os -> k (o::os)))

  (* Positions of the free variables in the closure, and its size. *)
  and captured l =
    let start = if l.laz <> NoLz then 3 else 1 in
    let kinds = List.map (fun y -> (y, repr.var y)) (fvs_lam l []) in
    let (mixeds, others) = List.partition (fun (_,k) -> k = Repr.Mixed) kinds in
    let (raws, vars) = List.partition (fun (_,k) -> k <> Repr.Word) others in
    let late = List.filteri (fun i _ -> i >= Repr.max_mixed) mixeds in
    let mixeds = List.filteri (fun i _ -> i < Repr.max_mixed) mixeds in
    let vars = List.map fst (vars @ late) in
    let nb = start + List.length vars in
    let nm = List.length mixeds in
    let at_mixed i (y,_) = (y, Repr.At_mixed(nb + i, i)) in
    (List.mapi (fun i y -> (y, Repr.At_value(start + i))) vars
     @ List.mapi at_mixed mixeds
     @ List.mapi (fun i (y,_) -> (y, Repr.At_raw(nb + nm + i))) raws,
     (nb - 1, 1 + nm + List.length raws))

  and closure x n l k =
    func n l;
    if closed l then k (const (clos_expr l)) else
      let (vars, size) = captured l in
      let slots = if l.laz <> NoLz then [Cst CUnit; Cst CUnit] else [] in
      let start = List.mapi (fun i o -> (i,o)) (Cst (CCode (code_name l)) :: slots) in
      fields (List.map (fun (y,p) -> (p, Var y)) vars) (fun vals others ->
        let c = k (Loc x) in
        let c = if l.laz = Parallel && not !filling then Seq(Spawn x, c) else c in
        Seq(Alloc(x, size, (if l.laz = NoLz then Closure_block else Lazy_block), start @ vals)
           , fill x others c))

  (* Low level code of a function with [n] arguments. *)
  and func n l =
    if not (Hashtbl.mem done_ l.arg.id) then
      begin
        Hashtbl.add done_ l.arg.id ();
        let rec args n l acc = match (n, l.body) with
          | (1, _)            -> (List.rev (l::acc), l)
          | (_, Valu(Lam l')) -> args (n-1) l' (l::acc)
          | _                 -> assert false
        in
        let (ls, last) = args n l [] in
        let kinds = limit_raws (List.map (fun l -> repr.arg l.node) ls) in
        let args = List.map2 (fun l kind -> receive kind (repr.var l.arg) (vname l.arg)) ls kinds in
        let params = List.concat_map fst args in
        let res = repr.result last.node in
        let where = match l.node with
          | Flow.Lam p when p <> ("",0,0) ->
             let (fn, pos) = position p in
             Printf.sprintf "%s, %s:%s" l.fun_name fn pos
          | _                             -> l.fun_name
        in
        let old = (!boxed, !mixed) in
        boxed := M.empty; mixed := M.empty;
        let body () =
          if l.laz = NoLz then term (Return res) last.body else
            Seq(Start "env",
            Join([("r",false)], term (Result Word) last.body,
              Seq(Lazy("env", Loc "r"), Ret [Loc "r"])))
        in
        let load (y,p) k () = read (repr.var y) (vname y) (Loc "env") p k in
        let body = List.fold_right load (fst (captured l)) body in
        let code = List.fold_right (fun (_,f) k () -> f k) args body () in
        boxed := fst old; mixed := snd old;
        let code =
          let get = let x = temp () in Seq(Value(x, Loc "env"), Ret [Loc x]) in
          let done_ = (Done (Loc "env"), get) in
          if l.laz = NoLz then code else
            let wait = { fn = Runtime "wait_task"; args = [Loc "env"]; raws = []; res = Repr.Word
                       ; alloc = `Yes } in
            If([done_; (Taken (Loc "env"), Tail wait)], code)
        in
        let closed = if closed l then Some (clos_expr l) else None in
        let names raw = List.map fst (List.filter (fun (_,r) -> r = raw) params) in
        funs := { name = code_name l; params = names false; raws = names true; res
                ; where; code
                ; env = not (direct l); closed; lazy_ = l.laz } :: !funs
      end

  (* The function with the closure as last argument. *)
  and fun_name l =
    if direct l then (ignore (const (clos_expr l)); code_name l ^ "_env")
    else code_name l

  and term k t : code = match t with
    | Valu v       -> (match k with
                       | Bind(Some x,_,_) -> valu ~x v (return k)
                       | _              -> valu v (return k))
    | Fix(x,v)     -> fix k x v
    | Appl(t,args) -> apply k t args
    | Let(y,t,u)   ->
       let u () = term k u in
       if y.const <> None then (constant t; u ())
       else if used y then
         let x = vname y in
         let fn o = if o = Loc x then u () else
           begin
             (match o with
              | Loc z when M.mem z !boxed -> boxed := M.add x (M.find z !boxed) !boxed
              | Loc z when M.mem z !mixed -> mixed := M.add x (M.find z !mixed) !mixed
              | Cst (CNum(kd,_))          -> boxed := M.add x (kd, o) !boxed
              | _                         -> ());
             Seq(Move(x,o), u ())
           end
         in
         term (Bind(Some x, repr.var y, fn)) t
       else term (Bind(None, Word, fun _ -> u ())) t
    | Save l       -> closure (temp ()) 1 l (fun o -> call k "save" l o)
    | Delm l       -> closure (temp ()) 1 l (fun o -> call k "delim" l o)
    | Rest(x,t)    -> term (Bind(None, Mixed, fun o -> close o (fun o -> Throw(vname x, o)))) t
    | Proj(p,v,l)  ->
       valu v (fun o ->
         let x = name k in
         let kind = repr.field p l and k () = return k (Loc x) in
         match blocks.read p with
         | At p                -> read kind x o p k
         | Dyn_values i        ->
            let y = temp () in Seq(Dyn(y, o, i), open_ kind x (Loc y) k)
         | Dyn_raws i          ->
            let r = temp () in Seq(Dyn_raw(r, o, i), box (integer kind) x r k)
         | exception Not_found -> Abort "unknown record")
    | Case(c,v,bs) -> valu v (fun o -> case k c o bs)
    | Prnt s       -> Seq(Print s, return k (Cst CUnit))
    | Clock(z,s)   ->
       let x = name k in
       values [z; s] (function
         | [z; s] -> Seq(Tick(x, z, s), return k (Loc x))
         | _      -> assert false)
    | Oper(kd,o,vs,l) ->
       values vs (fun os ->
         numbers os (fun ns ->
           let x = name k in
           match l with
           | Some (t,f) ->
              values [t; f] (fun l ->
                let res = Some (List.hd l, List.nth l 1) in
                Seq(Prim(x, kd, o, ns, res), return k (Loc x)))
           | None       ->
              let r = temp () in
              Seq(Prim(r, kd, o, ns, None), box (Prim.result kd o) x r (fun () -> return k (Loc x)))))
    | Nat(v,z,s)   ->
       let f = "to_nat" in
       if not (List.exists (fun g -> g.name = f) !funs) then to_nat f s;
       values [v; z] (fun os ->
         numbers [List.hd os] (fun raws ->
           result k Repr.Word { fn = Direct f; args = List.tl os; raws; res = Word; alloc = `Yes }))
    | Arr(i,kd,o,vs,node) -> array k i kd o vs node
    | Fail s       -> Abort s

  (* Read the raw integers. *)
  and numbers os k = match os with
    | []    -> k []
    | o::os ->
       let k o = numbers os (fun os -> k (o::os)) in
       match o with
       | Cst (CNum _)                     -> k o
       | Loc x when M.mem x !boxed        -> k (snd (M.find x !boxed))
       | Loc x when M.mem x !mixed        -> k (M.find x !mixed)
       | _     -> let x = temp () in Seq(Unbox(x, o, 0), k (Loc x))

  (* {5 Arrays} *)

  and elem_kind (a : Repr.array) : Repr.kind = match a.elements with
    | Values | Small _ -> Word
    | Numbers k        -> Raw k
    | Dynamic          -> Mixed

  (* The kind of an element that has just been read: it may be a block with an integer. *)
  and read_kind (a : Repr.array) : Repr.kind = if a.boxed then Mixed else elem_kind a

  (* The array of a view, or the array itself. *)
  and data (a : Repr.array) t k =
    if not a.view then k t else let d = temp () in Seq(View(d,t,0), k (Loc d))

  (* Number of elements, and first index. *)
  and bounds (a : Repr.array) t k =
    let (n, f) = (temp (), temp ()) in
    if a.view then Seq(View(n,t,1), Seq(View(f,t,2), k (Loc n) (Loc f)))
    else Seq(Length(n,t), if a.first then Seq(First(f,t), k (Loc n) (Loc f))
                          else k (Loc n) (Cst (CNum(Prim.u64,0L))))

  (* The array [x], from a new array in the variable that is given to [f]. *)
  and view (a : Repr.array) x n first f c =
    if not a.view then Seq(f x, c) else
      let d = temp () in Seq(f d, new_view x (Loc d) n first c)
  and new_view x d n first c =
    Seq(Alloc(x, (1,2), Values 0, [(0,d)]), Seq(Fill(x,1,n), Seq(Fill(x,2,first), c)))

  and literal x a kd first l k =
    if !filling then (Output.err_msg "An array cannot be in a recursive value."; exit 1);
    let numb n = Cst (CNum(kd,n)) in
    let n = Int64.of_int (List.length l) in
    let rec put x i l k = match l with
      | []    -> k ()
      | o::os ->
         give (elem_kind a) o (fun l ->
           Seq(Put_elem(Loc x, a, numb (Int64.of_int i), l), put x (i+1) os k))
    in
    values l (fun os -> match (a.elements, os) with
      | (Dynamic, o::_) ->
         (* the first element gives the representation *)
         give Mixed o (fun l -> Seq(New_array(x, a, Index kd, numb n, numb first, Element l),
                                    put_all x a 0 os k))
      | _               ->
         let y = if a.view then temp () else x in
         Seq(New_array(y, a, Index kd, numb n, numb first, Nothing), put y 0 os (fun () ->
           if a.view then new_view x (Loc y) (numb n) (numb first) (k (Loc x)) else k (Loc x))))

  (* Put elements in an array which may change its representation. *)
  and put_all x a i os k = match os with
    | []    -> k (Loc x)
    | o::os ->
       let numb = Cst (CNum(Prim.u64, Int64.of_int i)) in
       put_elem (Loc x) a numb o (fun t -> match t with
         | Loc x -> put_all x a (i+1) os k
         | _     -> assert false)

  (* Put a value in an array being built. The result is this array. *)
  and put_elem t a i o k =
    give (elem_kind a) o (fun l -> match l with
      | [p; r] ->
         let (x, y) = (temp (), temp ()) in
         Seq(Fit(x, y, t, p, r), Seq(Put_elem(Loc x, a, i, [Loc y; r]), k (Loc x)))
      | _      -> Seq(Put_elem(t, a, i, l), k t))

  (* Position of an index. *)
  and position_of_index (a : Repr.array) t i k =
    if not a.first then k i else
      let (f, j) = (temp (), temp ()) in
      Seq(First(f, t), Seq(Prim(j, Prim.u64, Prim.Sub, [i; Loc f], None), k (Loc j)))

  and array k i kd o vs node =
    let a = repr.array i in
    let x = name k in
    let return () = return k (Loc x) in
    let zero = Cst (CNum(kd,0L)) and one = Cst (CNum(kd,1L)) in
    let prim o l k = let y = temp () in Seq(Prim(y, Prim.u64, o, l, None), k (Loc y)) in
    values vs (fun os -> match ((o : Prim.array_op), os) with
      | (Get, [t;j])            ->
         data a t (fun t -> numbers [j] (fun l ->
           position_of_index a t (List.hd l) (fun j ->
             let (xs, next) = receive (elem_kind a) (read_kind a) x in
             Seq(Get_elem(List.map fst xs, a, t, j), next return))))
      | (Set, [t;j;v]) when a.view ->
         numbers [j] (fun l ->
           give (elem_kind a) v (fun v -> data a t (fun d -> match update (List.hd vs) with
             | Some _ ->
                position_of_index a d (List.hd l) (fun j ->
                  Seq(Put_elem(d, a, j, v), Seq(Move(x, t), return ())))
             | None   ->
                bounds a t (fun n first ->
                  prim Prim.Sub [List.hd l; first] (fun j ->
                    let y = temp () in
                    Seq(Copy_view(y, a, [d; n; first]),
                    Seq(Put_elem(Loc y, a, j, v),
                    new_view x (Loc y) n first (return ()))))))))
      | (Set, [t;j;v])          ->
         numbers [j] (fun l ->
           position_of_index a t (List.hd l) (fun j ->
             give (elem_kind a) v (fun l ->
               let set t l =
                 let copy = match update (List.hd vs) with
                   | None   -> Copy_array(x, t)
                   | Some _ -> Write(x, t, [])
                 in
                 Seq(copy, Seq(Put_elem(Loc x, a, j, l), return ())) in
               match l with
               | [p; r] ->
                  let (y, z) = (temp (), temp ()) in
                  Seq(Fit(y, z, t, p, r), set (Loc y) [Loc z; r])
               | _      -> set t l)))
      | (Make, [lo;hi;v])       ->
         numbers [lo; hi] (fun l ->
           let (lo, hi, n) = (List.hd l, List.nth l 1, temp ()) in
           Seq(Size(n, kd, lo, hi),
             give (elem_kind a) v (fun l ->
               view a x (Loc n) lo (fun x -> New_array(x, a, Index kd, Loc n, lo, Element l))
                 (return ()))))
      | (New, [t;lo;hi])        ->
         numbers [lo; hi] (fun l ->
           let (lo, hi, n) = (List.hd l, List.nth l 1, temp ()) in
           Seq(Size(n, kd, lo, hi),
             view a x (Loc n) lo (fun x -> New_array(x, a, Index kd, Loc n, lo, Like t))
               (return ())))
      | ((Left | Right), [t;m]) ->
         numbers [m] (fun l ->
           data a t (fun d -> bounds a t (fun n first ->
             let c = temp () in
             Seq(Cut(c, kd, n, first, List.hd l),
               if o = Left then new_view x d (Loc c) first (return ()) else
                 prim Prim.Sub [n; Loc c] (fun n ->
                   prim Prim.Add [first; Loc c] (fun first ->
                     new_view x d n first (return ())))))))
      | (Join, [t;u])           ->
         data a t (fun d -> bounds a t (fun n first ->
           data a u (fun e -> bounds a u (fun m next ->
             let (y, f) = (temp (), temp ()) in
             Seq(Join_views(y, a, [d; n; first; e; m; next]),
             Join([(f,true)], If([(Zero n, Yield [next])], Yield [first]),
             prim Prim.Add [n; m] (fun n -> new_view x (Loc y) n (Loc f) (return ()))))))))
      | ((Min | Max) , [t])     ->
         (* an empty array has the bounds 1 and 0 *)
         let r = temp () in
         bounds a t (fun n f ->
           Join([(r,true)],
             If([(Zero n, Yield [if o = Min then one else zero])],
               if o = Min then Yield [f] else
                 prim Prim.Sub [n; one] (fun m ->
                   prim Prim.Add [f; m] (fun m -> Yield [m]))),
             match a.index with
             | Some kd -> box kd x r return
             | None    ->
                data a t (fun d ->
                  mixed := M.add x (Loc r) !mixed; Seq(Index_mark(x, d), return ()))))
      | (In, [t;j;yes;no])      ->
         numbers [j] (fun l ->
           bounds a t (fun n first ->
             let test j = Seq(Prim(x, Prim.u64, Prim.Lt, [j; n], Some (yes, no)), return ()) in
             if a.first then prim Prim.Sub [List.hd l; first] test else test (List.hd l)))
      | (Init, [lo;hi;f])       ->
         numbers [lo; hi] (fun l ->
           let (lo, hi, n) = (List.hd l, List.nth l 1, temp ()) in
           let g = loop i (fun g arr f ->
             let (j, i, m) = (temp (), temp (), temp ()) in
             let index = new_var "i" in
             let body = box kd (vname index) i (fun () ->
               apply_elem a node f index (fun o ->
                 put_first arr a (Index kd) j m (fun k -> k (Loc i)) o (fun arr ->
                   prim Prim.Add [Loc j; one] (fun j ->
                     prim Prim.Add [Loc i; one] (fun i ->
                       prim Prim.Sub [Loc m; one] (fun m ->
                         Tail { fn = Direct g; args = [arr; Loc (vname f)]; raws = [j; i; m]
                              ; res = Word; alloc = `Yes }))))))
             in
             ([arr; vname f], [j; i; m], If([(Zero (Loc m), Ret [Loc arr])], body)))
           in
           Seq(Size(n, kd, lo, hi),
             build k a (Index kd) (Loc n) lo (fun arr ->
               { fn = Direct g; args = [arr; f]; raws = [zero; lo; Loc n]
               ; res = Word; alloc = `Yes })))
      | (Map, [f;t])            ->
         let b = repr.array (-i) in
         let first t k =
           if not a.first then k zero else
             let f = temp () in Seq(First(f, t), k (Loc f))
         in
         let start d f k = if a.view then position_of_index a d f k else k zero in
         let index t = match a.index with Some k -> Index k | None -> Same_index t in
         let element t j k =
           let y = new_var "x" in
           let (xs, next) = receive (elem_kind a) (read_kind a) (vname y) in
           Seq(Get_elem(List.map fst xs, a, t, j), next (fun () -> k y))
         in
         let g = loop i (fun g arr f ->
           let (src, j, m) = (temp (), temp (), temp ()) in
           (* the positions are the same, except in a view *)
           let s = if a.view then temp () else j in
           let next_src k = if a.view then prim Prim.Add [Loc s; one] (fun s -> k [s]) else k [] in
           let body = element (Loc src) (Loc s) (fun y ->
             apply_elem b node f y (fun o ->
               put_first arr b (index (Loc src)) j m (first (Loc src)) o (fun arr ->
                 prim Prim.Add [Loc j; one] (fun j ->
                   prim Prim.Sub [Loc m; one] (fun m ->
                     next_src (fun s ->
                       Tail { fn = Direct g; args = [arr; Loc (vname f); Loc src]
                            ; raws = [j; m] @ s; res = Word; alloc = `Yes }))))))
           in
           ([arr; vname f; src], [j; m] @ (if a.view then [s] else [])
           , If([(Zero (Loc m), Ret [Loc arr])], body)))
         in
         data a t (fun t' -> bounds a t (fun n lo -> start t' lo (fun s ->
           build k b (index t') n lo (fun arr ->
             { fn = Direct g; args = [arr; f; t']
             ; raws = [zero; n] @ (if a.view then [s] else [])
             ; res = Word; alloc = `Yes }))))
      | _                       -> assert false)

  (* Build an array with a loop. If the representation is not known, the loop allocates
     the array when it has the first element, and starts with an empty one. *)
  and build k (a : Repr.array) index n lo call =
    let arr = temp () in
    let n = if a.elements = Dynamic then Cst (CNum(Prim.u64,0L)) else n in
    let next = if not a.view then k else
                 Bind(None, Word, fun d -> let x = name k in new_view x d n lo (return k (Loc x)))
    in
    Seq(New_array(arr, a, index, n, lo, Nothing), result next Word (call (Loc arr)))

  (* Put the element number [j]. There are [m] elements from this one, and [first] gives
     the first index. *)
  and put_first arr a index j m first o k = match a.elements with
    | Dynamic ->
       give Mixed o (fun l -> match l with
         | [p; r] ->
            let (x, y, z, q) = (temp (), temp (), temp (), temp ()) in
            let create = first (fun lo ->
              Seq(New_array(y, a, index, Loc m, lo, Element [p; r]), Yield [Loc y])) in
            Join([(x, false)], If([(Zero (Loc j), create)], Yield [Loc arr]),
            Seq(Fit(z, q, Loc x, p, r),
            Seq(Put_elem(Loc z, a, Loc j, [Loc q; r]), k (Loc z))))
         | _      -> assert false)
    | _       -> put_elem (Loc arr) a (Loc j) o k

  (* The loop is a function: [f] gives its parameters and its code. *)
  and loop i f =
    let g = Printf.sprintf "array_%d" i in
    if not (List.exists (fun h -> h.name = g) !funs) then
      begin
        let old = (!boxed, !mixed) in
        boxed := M.empty; mixed := M.empty;
        let (params, raws, code) = f g (temp ()) (new_var "f") in
        boxed := fst old; mixed := snd old;
        funs := { name = g; params; raws; res = Word; env = false; where = g; code
                ; closed = None; lazy_ = NoLz } :: !funs
      end;
    g

  and apply_elem a node f y k =
    term (Bind(None, read_kind a, k)) (Appl(Valu (Var f), [(node, Valu (Var y))]))

  (* The successor is computed as many times as the machine integer says. *)
  and to_nat f s =
    let y = new_var "acc" in
    let (n, m) = (temp (), temp ()) in
    let s = match s with Con(c,i,Some _) -> Con(c, i, Some (Var y)) | _ -> s in
    let one = Cst (CNum(Prim.u64, 1L)) in
    let loop = valu s (fun s ->
      Seq(Prim(m, Prim.u64, Prim.Sub, [Loc n; one], None),
      Tail { fn = Direct f; args = [s]; raws = [Loc m]; res = Word; alloc = `Yes }))
    in
    let code = If([(Zero (Loc n), Ret [Loc (vname y)])], loop) in
    funs := { name = f; params = [vname y]; raws = [n]; res = Word; env = false; where = f; code
            ; closed = None; lazy_ = NoLz } :: !funs

  and call k fn l o =
    let c = { fn = Runtime fn; args = [Cst (CCode (fun_name l)); o]; raws = []; res = Repr.Word
            ; alloc = `Yes } in
    result k (repr.inner l) c

  (* The result of a call, which may be of this kind. *)
  and result k kind c = match k with
    | Return kind when kind = c.res -> Tail c
    | _                             ->
       let x = name k in
       let (l, next) = receive c.res kind x in
       Seq(Call(List.map fst l, c), next (fun () -> return k (Loc x)))

  (* The value of a constant is already known, but not the code of functions. *)
  and constant t = match t with
    | Valu(Lam l)
    | Fix(_,Lam l) -> func (arity l.node) l
    | _            -> ()

  and fix k x v = match v with
    | _ when x.const <> None -> constant (Fix(x,v)); valu (Var x) (return k)
    | Lam _                  -> valu ~x:(vname x) v (return k)
    | Con _ | Rec _          -> fix_block k (vname x) v
    | _                      -> valu v (return k)

  (* The block is allocated first, because the fields contain its address. There is
     no call before the end. *)
  and fix_block k x v =
    let (index, size, fs) = match v with
      | Con(c,n,Some (Rec(r,fs)))
           when constrs.merged c (match c with Flow.Con(_,s) -> s | _ -> "") ->
         (n, blocks.sizes r, List.map (fun (i,v) -> (blocks.position r i, v)) fs)
      | Con(c,n,Some w)  -> let (size, p) = con_arg c in (n, size, [(p,w)])
      | Rec(r,fs)        ->
         (0, blocks.sizes r, List.map (fun (i,v) -> (blocks.position r i, v)) fs)
      | _                -> (0, (0,0), [])
    in
    (* the header may have small fields instead of the index *)
    let index = match v with Con(c,_,_) when constrs.tagged c -> index | _ -> 0 in
    if size = (0,0) then valu v (return k) else
    let rec fill_all fs = match fs with
      | []        -> filling := false; return k (Loc x)
      | (p,v)::fs ->
         filling := true;
         valu v (fun o -> match p with
           | Repr.At_value i -> close o (fun o -> Seq(Store(x, i, o), fill_all fs))
           | _               ->
              give (kind_at p) o (fun l -> fill x [(p,l)] (fill_all fs)))
    in
    Seq(Alloc(x, size, Values index, holes size []), fill_all fs)

  (* The arguments are evaluated from right to left, then the function. *)
  and apply k t args =
    let rec eval args acc k = match args with
      | []        -> k acc
      | (n,u)::l  -> term (Bind(None, repr.arg n, fun o -> eval l ((n,o)::acc) k)) u
    in
    let rec fn (head : (op -> code) -> code) t args =
      let (n,_) = List.hd args in
      match arity n with
      | exception Not_found -> Abort "unknown function"
      | n'                  ->
      let now = List.filteri (fun i _ -> i < n') args in
      let later = List.filteri (fun i _ -> i >= n') args in
      let last = fst (List.nth now (List.length now - 1)) in
      let kinds = limit_raws (List.map (fun (k,_) -> repr.arg k) now) in
      operands (List.combine kinds (List.map snd now)) (fun args raws ->
      let call fn args alloc = { fn; args; raws; res = repr.result last; alloc } in
      let next c =
        if later = [] then result k (repr.value last) c else
          let x = temp () in
          Seq(Call([x], c), fn (fun k -> k (Loc x)) (Valu Unit) later)
      in
      match known n with
      | Some l when direct l ->
         let c = call (Direct (code_name l)) args (`Fun (code_name l)) in
         begin
           match t with
           | Valu(Var _ | Glob _) -> next c
           | Valu(Lam l)          -> func (arity l.node) l; next c
           | _                    -> head (fun _ -> next c)
         end
      | Some l               ->
         let f = code_name l in
         head (fun h -> next (call (Direct f) (args @ [h]) (`Fun f)))
      | None                 ->
         head (fun h -> next (call (Closure h) (args @ [h]) `Yes)))
    in
    eval (List.rev args) [] (fun args -> fn (fun k -> term (Bind(None,Word,k)) t) t args)

  (* The values and the raw integers for the arguments with these kinds. *)
  and operands l k = match l with
    | []           -> k [] []
    | (kind, o)::l ->
       give kind o (fun os ->
         operands l (fun args raws ->
           let raw r = List.filteri (fun i _ -> List.nth (parts kind) i = r) os in
           k (raw false @ args) (raw true @ raws)))

  and case k c o bs =
    match (k, bs) with
    | (Bind(x,kind,f), _::_::_) ->
       let x = match x with Some x -> x | None -> temp () in
       let c = case (Result kind) c o bs in
       let (xs, next) = receive kind kind x in
       Join(xs, c, next (fun () -> f (Loc x)))
    | _                    ->
    let bs = List.map (fun (s,y,t) -> (s, y, t, constrs.shape c s)) bs in
    let tagged = constrs.tagged c in
    let branch (s,y,t,shape) =
      let y = vname y and use = used y in
      let t () = term k t in
      if not use then t () else
        match shape with
        | Atoms                        -> Seq(Move(y, Cst CUnit), t ())
        | _ when constrs.merged c s    -> Seq(Move(y, o), t ())
        | _                            ->
           let kind = repr.field c s in
           let (_, p) = blocks.arg c s in
           read ~atomic:(shape = Both) kind y o p t
    in
    let tag bs =
      let all s = List.for_all (fun (_,_,_,r) -> r = s) bs in
      if all Atoms then Atoms_tag
      else if tagged then if all Blocks then Blocks_tag else Any_tag
      else
        let (s,_,_,_) = List.find (fun (_,_,_,s) -> s = Blocks) bs in
        Same_tag (index info s)
    in
    let has s = List.exists (fun (_,_,_,r) -> r = s) in
    let rec select bs = match bs with
    | []        -> Abort "unknown constructor"
    | [br]      -> branch br
    | [(c1,_,_,s1) as b1; (c2,_,_,s2) as b2]  ->
       let test = match (s1, s2) with
         | (Atoms , Blocks) -> Atomic o
         | (Blocks, Atoms ) -> Block o
         | _                -> Has_tag(tag bs, o, index info c1, index info c2)
       in
       If([(test, branch b1)], branch b2)
    | _ when has Atoms bs && has Blocks bs && not (has Both bs) ->
       let (atoms, blocks) = List.partition (fun (_,_,_,s) -> s = Atoms) bs in
       If([(Atomic o, select atoms)], select blocks)
    | _         ->
       let fn ((s,_,_,_) as br) = (index info s, branch br) in
       Switch(tag bs, o, List.map fn bs)
    in
    select bs
  in
  (* instructions of the main function, last first *)
  let main = ref [] in
  let do_file (f, defs) =
    let set g =
      let (_, pos) = position (g.gfile, g.gpos, 0) in
      let code = term (Return Word) g.gterm in
      let name = Printf.sprintf "init_%s" g.gname in
      let where = Printf.sprintf "%s, %s:%s" g.gname f pos in
      funs := { name; params = []; raws = []; res = Repr.Word; env = false; where; code; closed = None
              ; lazy_ = NoLz } :: !funs;
      main := (glob_expr g, name) :: !main
    in
    List.iter (fun g -> if g.gconst <> None then constant g.gterm else set g) defs
  in
  List.iter do_file files;
  let is_used f = match f.closed with
    | Some c -> Hashtbl.mem closures c
    | None   -> false
  in
  let direct f = not (is_used f || f.env || f.lazy_ <> NoLz) in
  let funs = remove_params direct (List.rev !funs) in
  (* fewer functions allocate without the useless instructions *)
  let sink_all funs =
    let allocates = allocating funs in
    List.map (fun f -> { f with code = sink allocates f.code }) funs
  in
  let funs = sink_all funs in
  let allocates = allocating funs in
  let is_env f = List.exists (fun g -> g.name = f && g.env) funs in
  let parallel = List.exists (fun f -> f.lazy_ = Parallel) funs in
  let has_hp f = allocates f || is_env f in
  let nums = Hashtbl.fold (fun c () l -> match c with
    | CNum(_,n) when not (List.mem n l) -> n::l
    | _                                 -> l) closures [] in
  let funs = add_last is_used funs in
  llvm_program allocates has_hp is_used parallel (index_bits info) nums funs (List.rev !main) ch

(** {5 Main function} *)

(** Print the records that can be written in the block of an older one, and check it. *)
let temporal = ref false

let print_temporal info =
  let start = Sys.time () in
  let results = analyse ~all:true info in
  let open Temporal in
  let time = Sys.time () -. start in
  let print (c, r) =
    let msg = match r with
      | Nothing_to_reuse                      -> None
      | Reuse {old; changes}                  ->
         Some (Printf.sprintf "reuses %s, %d of %d fields change" old.name
                 (List.length changes) (List.length c.fields))
      | Refused (s, w)                        -> Some ("no: " ^ reason (s, w))
    in
    let name = Option.default "{}" c.con in
    Option.iter (Output.out "%s %s %s\n%!" (position_of c.node) name) msg
  in
  List.iter print results;
  let s = Simulate.run info (reuses results) in
  Output.out "records: %d built, %d in an old block, %d errors, analysis: %.3fs\n%!"
    s.built s.reused s.errors time

let clang = ref "clang"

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
    let k = String.index s (if s.[0] = '{' then '}' else ']') in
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
         | [c; a; b] ->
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

(** Compile and link the program [src]. *)
let link src exe =
  let tmp = Filename.temp_file "pml" "" in
  let q = Filename.quote in
  let file s = tmp ^ s in
  let run fmt =
    Printf.ksprintf (fun cmd ->
      if Sys.command cmd <> 0 then
        (Output.err_msg "This command failed: %s" cmd; exit 1)) fmt
  in
  let first_line cmd =
    let ch = Unix.open_process_in cmd in
    let l = try input_line ch with End_of_file -> "" in
    ignore (Unix.close_process_in ch); l
  in
  let ch = open_out (file ".c") in
  let ic = open_in src in
  if input_line ic = "; PARALLEL" then output_string ch "#define PARALLEL\n";
  close_in ic;
  output_string ch Runtime.code; close_out ch;
  run "%s %s -Xclang -disable-llvm-passes -fno-strict-aliasing -fno-pic -pthread \
       -emit-llvm -S %s -o %s" !clang !level (q (file ".c")) (q (file "0.ll"));
  (* otherwise they cannot be inlined in the functions of the program *)
  run "sed -E 's/ \"(target-cpu|target-features|tune-cpu)\"=\"[^\"]*\"//g' %s > %s"
    (q (file "0.ll")) (q (file ".ll"));
  run "llvm-link -suppress-warnings %s %s -o %s"
    (q (file ".ll")) (q src) (q (file "1.bc"));
  (* This pass removes unused results from functions which end with [musttail], and the
     code is not valid any more. *)
  let passes = first_line (Printf.sprintf
    "opt -passes='internalize,default<%s>' -print-pipeline-passes -disable-output \
     /dev/null | sed 's/deadargelim,//g'" (String.sub !level 1 (String.length !level - 1))) in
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
  (* the GC needs the frame pointer to find the return addresses *)
  let frames = if first_line "uname -m" = "x86_64" then "" else "--frame-pointer=all" in
  run "llc %s -relocation-model=static %s -filetype=obj %s -o %s" !level frames
    (q (file "4.bc")) (q (file ".o"));
  run "%s -no-pie -pthread %s -o %s" !clang (q (file ".o")) (q exe);
  List.iter (fun s -> Sys.remove (file s))
    [""; ".c"; "0.ll"; ".ll"; "1.bc"; "2.ll"; "3.ll"; "4.bc"; ".o"]

let compile : Flow_data.edges -> unit = fun edges ->
  match !output with
  | None    -> ()
  | Some fn ->
  let lost = Flow_data.(all (fun d -> d.lost)) in
  if lost <> [] then
    begin
      let fn (f,s,e) = Output.err_msg "The flow of the values is unknown at %s:%d-%d: \
                                       this program can not be compiled." f s e in
      List.iter fn lost; exit 1
    end;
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
  let edges ids =
    let fn ((name,_) as id, _) = name = "" || Hashtbl.mem ids id in
    List.concat_map snd (List.filter fn edges)
  in
  let pure = Live.pure_calls edges def roots_t in
  let rec fixpoint ids =
    let edges = edges ids in
    let users = Flow.users edges in
    let live = Live.compute pure users def roots_t in
    let news = List.filter (fun id -> not (Hashtbl.mem ids id))
                 (List.of_seq (Hashtbl.to_seq_keys live.defs)) in
    List.iter (fun id -> Hashtbl.add ids id ()) news;
    if news <> [] then fixpoint ids else (users, live)
  in
  let (users, live) = fixpoint (Hashtbl.create 11) in
  let links = Live.links users live in
  let layout = Layout.compute links in
  Layout.log layout;
  let users k = List.filter (Hashtbl.mem live.nodes) (users k) in
  let tbl () = Hashtbl.create 1001 in
  let info = { live; layout; single = single live links; users; terms = def; globs = tbl (); defs = ref []
             ; file = ref ""; name = ref ""; deps = tbl ()
             ; lams = tbl (); apps = tbl (); cons = tbl (); updates = ref [] } in
  List.iter (fun d -> ignore (glob info d)) (List.rev !roots);
  if !temporal then print_temporal info else
  let to_file fn =
    let ch = open_out fn in
    print info ch; close_out ch
  in
  if Filename.check_suffix fn ".ll" then to_file fn
  else
    begin
      let tmp = Filename.temp_file "pml_" ".ll" in
      to_file tmp; link tmp fn; Sys.remove tmp
    end
