(** Low level code, between the terms and LLVM, and its transformations. *)

open Extra
open Ast
open Ir

(** Operands: constants, or variables, which contain values, or raw machine integers
    when this is said. *)
type op = Cst of const | Loc of string

(** Type of the indexes of a new array: this one, or the one of another array. *)
type index_type = Index of Prim.kind | Same_index of op

(** Contents of a new array: an element, or nothing yet. In the second case, the array has
    the representation of the given one if it is not known before. *)
type contents = Element of op list | Like of op | Nothing

(** The words of a block, in registers: number of values, and positions of the integers. *)
type pieces = { values : int; words : int list }

type register = Address | Hidden_address | Integer

(** The values, the header, and the integers. The processor only has three registers for the
    results that are addresses, and one is for the allocation pointer: the next values are
    in the registers of the floating point numbers, as the integers. *)
let registers : pieces -> register list = fun p ->
  List.init p.values (fun i -> if i < 2 then Address else Hidden_address)
  @ Integer :: List.map (fun _ -> Integer) p.words

type callee =
  | Direct  of string
  | Closure of op          (** also the last argument *)
  | Runtime of string

type call =
  { fn    : callee
  ; args  : op list
  ; raws  : op list        (** arguments that are raw integers *)
  ; res   : Repr.kind
  ; pieces : pieces option (** the result is not in a block, see [Pieces] *)
  ; from  : Flow.t         (** the application in the source *)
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
  | Plug  of string * int * op * bool
  (** Write the missing field of a block, see [Modcons]. Is the value a new block ? *)
  | Unbox of string * op * int                 (** read a raw integer *)
  | Dyn_raw of string * op * int
  (** the same after the values, with a position modulo the number of raw integers *)
  | Arg_raw of string * op                     (** the first word, if it may be atomic *)
  | Fill  of string * int * op                 (** write a raw integer *)
  | Load_mixed of string * string * op * int * int * Repr.mixed * bool
  (** Value and raw integer, one of them is used. Position in the block and in the mask,
      type of the integers, and is it possibly atomic ? *)
  | Load_packed of string * string * op * Repr.packed
  | Pack  of string * bool * (Repr.packed * op * op) list
  (** Write all the packed fields. If the block is the last one, free the unused words. *)
  | Fill_mixed of string * int * int * Repr.mixed * op * op (** write one of them, in a new block *)
  | Load_small of string * op * int * Repr.small * bool
  (** raw integer, or constructor: position in the header, and is it possibly atomic ? *)
  | Fill_small of string * int * Repr.small * op (** in a new block *)
  | Header of string * (int * int) * int * (int * Repr.small * op) list
  (** raw integer: the header of a block, with its size, its index and its small fields *)
  | Group of string * pieces * string list
  (** This variable is a block which does not exist: we only read its fields. *)
  | Size  of string * Prim.kind * op * op
  (** number of indexes between these bounds *)
  | New_array of string * Repr.array * index_type * op * op * contents
  (** Number of elements, first index, and possibly an element that all the array contains.
      Without it, an array with several representations is empty. *)
  | Copy_array of string * Repr.array * op
  | Copy_part of string * Repr.array * op list
  (** a part and its bounds, or two parts and the first and last indexes, as in [Prim]:
      there is only a copy if they are not already in an array with these bounds *)
  | Length of string * op
  | Index_mark of string * op                  (** type of the indexes, as a mark *)
  | First of string * op                       (** if it is in the array *)
  | Get_elem of string list * Repr.array * op * op
  | Put_elem of op * Repr.array * op * op list
  | Put_all of op * Repr.array * Prim.kind * int64 list
  (** all the elements of an array of numbers, which are known *)
  | Fit of string * string * op * op * op
  (** array and element, such that the element can be put in the array *)
  | Open  of string * string * op
  (** the same as [Load_mixed], from a value that is possibly a block with an integer *)
  | Box   of string * op * op                  (** block with a raw integer, and the mark of its type *)
  | Call_c of string * Prim.extern * (op * (Repr.array * Prim.kind) option) list
  (** function of C: raw integers and arrays *)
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
  | Young   of op                              (** is this block in a minor heap ? *)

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
  ; pieces : pieces option (** the result is not in a block, see [Pieces] *)
  ; env    : bool        (** is the closure an argument ? *)
  ; where  : string      (** comment *)
  ; code   : code
  ; closed : const option (** constant closure *)
  ; lazy_  : laz
  ; callcc : bool        (** may it use continuations ? *)
  ; fresh  : string option
  (** parameter which is a block that has just been allocated, see [Modcons] *)
  ; origin : string option (** the function of which this is a version *) }

(** The registers for a kind: do they contain raw integers ? *)
let parts : Repr.kind -> bool list = fun k -> match k with
  | Word  -> [false]
  | Raw _ -> [true]
  | Mixed -> [false; true]

let test_op t = match t with
  | Atomic o | Block o | Has_tag(_,o,_,_) | Done o | Taken o | Zero o | Is_raw o | Young o -> o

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
        | Call_c(_,e,_) -> Prim.may_wait e   (* the others may collect the heaps of this thread *)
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

(** Is a block that was in the active heap still there after this instruction? The
    allocations of blocks have their own test. *)
let keeps_young : (string -> bool) -> instr -> bool = fun allocates i -> match i with
  | Call(_,c) -> not (may_alloc allocates c)
  | Move _ | Load _ | Dyn _ | Arg _ | Unbox _ | Dyn_raw _ | Arg_raw _ | Load_mixed _
  | Load_packed _ | Load_small _ | Open _ | Prim _ | Store _ | Fill _ | Fill_mixed _
  | Fill_small _ | Pack _ | Length _ | Index_mark _ | First _ | Get_elem _ | Plug _
  | Alloc _ | Box _ | Header _ | Group _ -> true
  | _               -> false

(** The same for some code, where the allocations are not accepted. *)
let rec quiet : (string -> bool) -> code -> bool = fun allocates c -> match c with
  | Seq((Alloc _ | Box _),_) -> false
  | Seq(i,c)                 -> keeps_young allocates i && quiet allocates c
  | Join(_,c,d)              -> quiet allocates c && quiet allocates d
  | _                        -> List.for_all (quiet allocates) (branches c)

(** Operands that these instructions write in a block. *)
let written i = match i with
  | Fill(_,_,o) | Fill_small(_,_,_,o) -> [o]
  | Fill_mixed(_,_,_,_,p,r)           -> [p; r]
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
    | Unbox(_,o,_) | Dyn_raw(_,o,_) | Arg_raw(_,o)
    | Load_mixed(_,_,o,_,_,_,_) | Load_packed(_,_,o,_) | Open(_,_,o) | Load_small(_,o,_,_,_) -> op o
    | Header(_,_,_,l)         -> List.exists (fun (_,_,o) -> op o) l
    | Group(_,_,l)            -> List.mem x l
    | Pack(y,_,l)             -> y = x || List.exists (fun (_,p,r) -> op p || op r) l
    | Size(_,_,a,b) | Box(_,a,b) -> op a || op b
    | New_array(_,_,k,a,b,l)  ->
       let l = match l with Element l -> l | Like t -> [t] | Nothing -> [] in
       List.exists op (a::b::l) || (match k with Same_index t -> op t | Index _ -> false)
    | Copy_array(_,_,o) | Length(_,o) | Index_mark(_,o) | First(_,o) -> op o
    | Copy_part(_,_,l)        -> List.exists op l
    | Get_elem(_,_,a,b)       -> op a || op b
    | Put_elem(a,_,b,l)       -> List.exists op (a::b::l)
    | Put_all(a,_,_,_)        -> op a
    | Fit(_,_,a,b,c)          -> op a || op b || op c
    | Fill_small(y,_,_,o)     -> y = x || op o
    | Fill_mixed(y,_,_,_,p,r)  -> y = x || op p || op r
    | Call_c(_,_,l)             -> List.exists (fun (o,_) -> op o) l
    | Prim(_,_,_,os,None)       -> List.exists op os
    | Prim(_,_,_,os,Some(t,f))  -> List.exists op (t::f::os)
    | Alloc(_,_,_,fs)         -> List.exists (fun (_,o) -> op o) fs
    | Last(_,o)               -> op o
    | Write(_,o,fs)           -> op o || List.exists (fun (_,o) -> op o) fs
    | Store(y,_,o) | Fill(y,_,o) | Lazy(y,o) | Plug(y,_,o,_) -> y = x || op o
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
  | Seq(Call_c(_,e,_),_) when Prim.may_wait e -> 0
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
         | Arg_raw(x,_) | Load_small(x,_,_,_,_) | Box(x,_,_) | Prim(x,_,_,_,_)) as i, c) ->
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
  | First _ | Get_elem _ | Prim _ | Print _ | Last _ | Write(_,_,[]) | Header _ | Group _ | Put_all _ -> false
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
         (before, { c with args = List.rev args }, c.res = Repr.Word && c.pieces = None && not (Hashtbl.mem old_result g))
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
         | Alloc(x,_,_,_) | New_array(x,_,_,_,_,_) | Copy_array(x,_,_) | Copy_part(x,_,_) | Last(x,_) ->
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
