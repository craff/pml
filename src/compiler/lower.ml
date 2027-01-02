(** From the terms to the low level code. *)

open Extra
open Ast
open Ir
open Code
open Llvm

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
  let repr = components (Live.links info.class_ info.users cons) in
  let split = Hashtbl.create 101 in
  let both s t = if s = t then s else Both in
  let add tbl k s =
    Hashtbl.replace tbl k (match Hashtbl.find_opt tbl k with Some r -> both r s | None -> s)
  in
  (* for each class, then for each case *)
  let classes = Hashtbl.create 101 and shapes = Hashtbl.create 101 in
  let first = Hashtbl.create 101 in
  let fn k =
    let args = Hashtbl.find_all info.cons k in
    let id = (info.class_ k, name k) in
    Hashtbl.replace first id k;
    List.iter (fun arg -> add classes id (if arg = None then Atoms else Blocks)) args;
    let mergeable arg = match arg with
      | Some(Rec _) | None -> true
      | Some _             -> false
    in
    if not (List.for_all mergeable args) then
      Hashtbl.replace split (repr k, name k) ()
  in
  List.iter fn cons;
  let fn ((_, c) as id) s =
    List.iter (fun u -> add shapes (u, c) s) (cases (Hashtbl.find first id))
  in
  Hashtbl.iter fn classes;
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

(** Variables that are used. An update also uses its old record. *)
let used_vars : (valu -> Temporal.reuse option) -> (string * glob list) list -> var -> bool =
  fun reused files ->
  let tbl = Hashtbl.create 1001 in
  let add (x : var) = Hashtbl.replace tbl x.id () in
  let rec valu v =
    Option.iter (fun (r : Temporal.reuse) -> add r.old) (reused v);
    match v with
    | Var x           -> add x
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
    | Ext(_,vs)      -> List.iter (fun (_,v) -> valu v) vs
    | Prnt _
    | Clock _
    | Fail _          -> ()
  in
  List.iter (fun (_,defs) -> List.iter (fun g -> term g.gterm) defs) files;
  fun x -> Hashtbl.mem tbl x.id

(** {5 Records written in the block of an old one} *)

let position_of k =
  let (fn, p) = position (Annots.loc k) in
  Printf.sprintf "%s:%s" fn p

(** Number of bits for the index of a constructor. *)
let index_bits info =
  Repr.width (Layout.M.fold (fun _ i n -> max i n) info.layout.constrs 0)

let representation info =
  let links = Live.links info.class_ info.users (nodes info.live.nodes) in
  let repr = Repr.compute info (calls info) links in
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

let analyse ?representation:r ~all info =
  let (constrs, _, blocks) = match r with Some r -> r | None -> representation info in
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

(** The program is refused if an update is not possible. We also give the representation. *)
let updates info consts =
  let error k = Output.err_msg "%s: no update, the new value is not built here." (position_of k) in
  if !(info.not_built) <> [] then (List.iter error !(info.not_built); exit 1);
  let first = representation info in
  if !(info.updates) = [] then ((fun _ -> None), first) else
    let refused results =
      List.exists (function (_, Temporal.Refused _) -> true | _ -> false) results in
    (* the program cannot write in a constant *)
    let find consts =
      let results = analyse ~representation:first ~all:false info in
      if consts = [] || not (refused results) then (results, first) else
        begin
          List.iter (fun (_, remove) -> remove ()) consts;
          let test (add, remove) =
            add (); if refused (analyse ~all:false info) then remove () in
          if not (refused (analyse ~all:false info)) then List.iter test consts;
          let last = representation info in
          (analyse ~representation:last ~all:false info, last)
        end
    in
    let (results, last) = find consts in
    let error (c, r) = match r with
      | Temporal.Refused(s,w) ->
         Output.err_msg "%s: no update, %s." (position_of c.Temporal.node) (reason (s,w));
         true
      | _                     -> false
    in
    if List.mem true (List.map error results) then exit 1;
    (reuses results, last)

(** {5 Annotations} *)

let rec iter_calls : (bool -> call -> unit) -> code -> unit = fun fn c -> match c with
  | Tail c           -> fn true c
  | Seq(Call(_,c0),c) -> fn false c0; iter_calls fn c
  | Seq(_,c)         -> iter_calls fn c
  | Join(_,c,d)      -> iter_calls fn c; iter_calls fn d
  | _                -> List.iter (iter_calls fn) (branches c)

(** Check the annotations of the calls, before [Modcons.transform], and after for the
    result. *)
let check_calls : info -> low_fun list -> low_fun list -> unit = fun info funs ->
  let has a (c : call) = Annots.has info.annots a c.from in
  let error (c : call) msg = Annots.error info.annots (position_of (Ann (Annots.loc c.from))) msg in
  let before is_tail c =
    if has "tail" c && not is_tail then error c "#tail, but this is not a tail call" in
  List.iter (fun f -> iter_calls before f.code) funs;
  fun after ->
    let source f = match f.origin with Some g -> g | None -> f.name in
    let check f is_tail c =
      if not is_tail && has "tail" c then
        error c "#tail, but the function fills a constructor after this call: see #tailcons";
      if not is_tail && has "tailcons" c then
        error c ("#tailcons, but this call is not a jump: " ^ Modcons.reason funs (source f) c)
    in
    List.iter (fun f -> iter_calls (check f) f.code) after

(** Check the annotations [#loop] and [#erased] of the functions, from their
    λ-abstractions. *)
let check_functions : info -> (string, lam list) Hashtbl.t -> low_fun list -> unit =
  fun info sources funs ->
    let check f =
      let name = match f.origin with Some g -> g | None -> f.name in
      match Hashtbl.find_opt sources name with
      | None    -> ()
      | Some ls ->
         let error (l : lam) = Annots.error info.annots (position_of (Ann (Annots.loc l.node))) in
         let erased (l : lam) =
           if Annots.has info.annots "erased" l.node && uses (vname l.arg) f.code then
             error l (Printf.sprintf "#erased, but %s uses %s" l.fun_name l.arg.name)
         in
         List.iter erased ls;
         let l = List.hd ls in
         let loop is_tail (c : call) = match c.fn with
           | Direct g when not is_tail && c.from <> Flow.Non && g = name ->
              error l (Printf.sprintf "#loop, but the call at %s is not a jump: %s"
                         (position_of (Ann (Annots.loc c.from))) (Modcons.reason funs name c))
           | _ -> ()
         in
         if Annots.has info.annots "loop" l.node then iter_calls loop f.code
    in
    List.iter check funs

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
  let data = Constants.create info in
  let consts = Constants.find info data (List.concat_map snd files) in
  let (update, (constrs, repr, blocks)) = updates info consts in
  let used = used_vars update files in
  (* there are fewer free variables *)
  let again g =
    let c = find_const g.gterm in if not (is_known g.gconst) then g.gconst <- c in
  List.iter (fun (_,defs) -> List.iter again defs) files;
  let { arity; known; by_address } = calls info in
  let temp () = Printf.sprintf "t_%d" (new_id ()) in
  (* functions already translated, and constant closures that are used *)
  let done_ = Hashtbl.create 101 in
  let funs = ref [] in
  let sources = Hashtbl.create 101 in    (* λ-abstractions of the functions *)
  let closures = Hashtbl.create 101 in
  (* true if there is a block in scope whose fields are not known yet *)
  let filling = ref false in
  (* the blocks built by the current function, with their raw integers *)
  let boxed = ref M.empty in
  (* the raw integers of the variables with two registers *)
  let mixed = ref M.empty in
  (* the blocks of the constants, last first *)
  let statics = ref [] in
  (* Is the closure useless for a direct call ? *)
  let direct l = l.laz = NoLz && closed l in
  let name k = match k with Bind(Some x,_,_) -> x | _ -> temp () in
  let rec const c =
    if not (Hashtbl.mem closures c) then
      begin
        Hashtbl.add closures c ();
        match c with
        | CData id ->
           let b = static (Hashtbl.find data.blocks id) in statics := (id, b) :: !statics
        | CClos f  -> Option.iter (fun l -> func (arity l.node) l) (Hashtbl.find_opt data.lams f)
        | _        -> ()
      end;
    Cst c

  (* A block that the compiler writes, as [record] and [block] do. *)
  and static b =
    let place r fs = List.map (fun (i,c) -> (blocks.position r i, c)) fs in
    let (index, size, fs) = match b with
      | Constants.Record(r,fs) -> (0, blocks.sizes r, place r fs)
      | Constants.Cons(c,n,a)  ->
         let n = if constrs.tagged c then n else 0 in
         let s = match c with Flow.Con(_,s) -> s | _ -> "" in
         match (a, constrs.merged c s) with
         | (CData id, true) ->
            (match Hashtbl.find data.blocks id with
             | Record(r,fs) -> (n, blocks.sizes r, place r fs)
             | Cons _       -> assert false)
         | _                -> let (size, p) = con_arg c in (n, size, [(p, a)])
    in
    List.iter (fun (_,c) -> ignore (const c)) fs;
    static_block size index fs

  and valu ?x v (k : op -> code) : code =
    let x () = match x with Some x -> x | None -> temp () in
    match value_const info v with Some c -> k (const c) | None ->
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
       if Annots.has info.annots "const" c then not_const c;
       let n = if constrs.tagged c then n else 0 in
       (match (v, c) with
        | (Rec(r,fs), Flow.Con(_,s)) when constrs.merged c s ->
           record (x ()) v r n fs k
        | _ -> let (size, p) = con_arg c in block (x ()) n size [(p,v)] k)
    | Rec(r,fs)       ->
       if Annots.has info.annots "const" r then not_const r;
       record (x ()) v r 0 fs k
    | Tab(i,kd,n,l)   -> literal (x ()) (repr.array i) kd n l k
    | Lam l           -> closure (x ()) (arity l.node) l k

  (* Size and position for the argument of a constructor which is not a merged record. *)
  and con_arg c = match c with Flow.Con(_,s) -> blocks.arg c s | _ -> ((1,0), At_value 0)

  and record x v r index fs k =
    let place = List.map (fun (i,v) -> (blocks.position r i, v)) in
    match update v with
    | None                  -> block x index (blocks.sizes r) (place fs) k
    | Some { old; changes } ->
       let young = List.memq v !(info.youngs) in
       let fs = if young then fs else List.filter (fun (i,_) -> List.mem i changes) fs in
       fields (place fs) (fun fs others -> valu (Var old) (fun o ->
         if not young then Seq(Write(x, o, fs), fill x others (k (Loc x))) else
           let positions = List.map (blocks.position r) changes in
           let changed p = List.mem p positions in
           let written = List.filter (fun (i,_) -> changed (At_value i)) fs in
           let (y, z) = (temp (), temp ()) in
           let write = Seq(Write(y, o, written),
             fill y (List.filter (fun (p,_) -> changed p) others) (Yield [Loc y])) in
           Join([(x,false)], If([(Young o, write)],
             new_block z index (blocks.sizes r) fs others (Yield [Loc z])), k (Loc x))))

  and not_const k =
    if !Constants.max_size > 0 then Annots.error info.annots (position_of (Ann (Annots.loc k)))
      ("#const, but this value is not computed by the compiler: it uses a variable, it is not \
        pure, or it is too big (see the option --constants)")

  (* The fields are computed before the allocation, except in [fix]. *)
  and block x index size fs k =
    fields fs (fun fs others -> new_block x index size fs others (k (Loc x)))
  and new_block x index size fs others c =
    Seq(Alloc(x, size, Values index, holes size fs), fill ~last:true x others c)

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
    | At_raw(_,kd) -> Raw kd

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
      | (At_raw(i,_)   , [r])   -> Seq(Fill(x,i,r), c)
      | (At_mixed(i,b,n), [p;r]) -> Seq(Fill_mixed(x,i,b,n,p,r), c)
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
    (* The flow only has numbers here: the other values are [{}], for instance in a function
       which has the convention of another one, because they call the same one at the end. *)
    | Raw kd -> if has_number o then numbers [o] k else k [Cst (CNum(kd,0L))]
    | Mixed ->
       match o with
       | Cst (CNum(kd,_))           -> k [Cst (CMark kd); o]
       | Loc x when M.mem x !boxed  ->
          let (kd, r) = M.find x !boxed in k [Cst (CMark kd); r]
       | Loc x when M.mem x !mixed  -> k [o; M.find x !mixed]
       | _                          -> k [o; Cst CUnit]

  and has_number o = match o with
    | Cst (CNum _) -> true
    | Loc x        -> M.mem x !boxed || M.mem x !mixed
    | _            -> false

  (* Put the integer in a block, if there is one. *)
  and close o k = match o with
    | Loc x when M.mem x !mixed ->
       if !filling then (Output.err_msg "Too many fields in a recursive value."; exit 1);
       let (y, z) = (temp (), temp ()) in
       let box = Seq(Box(z, M.find x !mixed, o), Yield [Loc z]) in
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
    | At_raw(i,kd) ->
       let r = temp () in
       Seq((if atomic then Arg_raw(r,o) else Unbox(r,o,i)), box kd x r k)
    | At_small(i, (Number kd as s)) ->
       let r = temp () in Seq(Load_small(r,o,i,s,atomic), box kd x r k)
    | At_small(i,s) -> Seq(Load_small(x,o,i,s,atomic), k ())
    | At_mixed(i,b,n) ->
       let r = temp () in
       mixed := M.add x (Loc r) !mixed; Seq(Load_mixed(x,r,o,i,b,n,atomic), k ())
    | At_packed p   ->
       let r = temp () in
       mixed := M.add x (Loc r) !mixed; Seq(Load_packed(x,r,o,p), k ())

  (* A value for a raw integer that has just been read. *)
  and box kd x r k = boxed := M.add x (kd, Loc r) !boxed; Seq(Box(x, Loc r, Cst (CMark kd)), k ())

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
    let at_mixed i (y,_) = (y, Repr.At_mixed(nb + i, i, In_header (3 * i))) in
    (List.mapi (fun i y -> (y, Repr.At_value(start + i))) vars
     @ List.mapi at_mixed mixeds
     @ List.mapi (fun i (y,kind) -> match kind with Repr.Raw kd -> (y, Repr.At_raw(nb + nm + i, kd)) | _ -> assert false) raws,
     (nb - 1, 1 + nm + List.length raws))

  and closure x n l k =
    func n l;
    if closed l then k (const (clos_expr l)) else
      let (vars, size) = captured l in
      let slots = if l.laz <> NoLz then [Cst CUnit; Cst CUnit] else [] in
      let code = if by_address l then CCode (code_name l) else CUnit in
      let start = List.mapi (fun i o -> (i,o)) (Cst code :: slots) in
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
        let where = match Flow.source l.node with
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
            let wait = { fn = Runtime "wait_task"; args = [Loc "env"]; raws = []; res = Repr.Word; pieces = None
                       ; from = Flow.Non; alloc = `Yes } in
            If([done_; (Taken (Loc "env"), Tail wait)], code)
        in
        let closed = if closed l then Some (clos_expr l) else None in
        let names raw = List.map fst (List.filter (fun (_,r) -> r = raw) params) in
        Hashtbl.replace sources (code_name l) ls;
        funs := { name = code_name l; params = names false; raws = names true; res; pieces = None
                ; where; code
                ; env = not (direct l); closed; lazy_ = l.laz; callcc = not (info.no_callcc last.node); fresh = None; origin = None } :: !funs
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
    | Let(y,t,Valu(Var z)) when y == z && y.const = None -> term k t
    | Let(y,t,u)   ->
       let is_value = match t with Valu _ -> true | _ -> false in
       (match List.assq_opt y !(info.erased) with
        | Some l when used y || not (is_value || y.const <> None) ->
           Annots.error info.annots (position_of l) ("#erased, but the program computes " ^ y.name)
        | _ -> ());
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
    | Save l       -> closure (temp ()) 1 l (fun o -> call k (if !(info.here) l then "save_here" else "save") l o)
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
         | Dyn_raws(i,kd)      ->
            let r = temp () in Seq(Dyn_raw(r, o, i), box kd x r k)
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
           result k Repr.Word { fn = Direct f; args = List.tl os; raws; res = Word; pieces = None; from = Flow.Non; alloc = `Yes }))
    | Arr(i,kd,o,vs,node) -> array k i kd o vs node
    | Ext(e,vs)    ->
       let x = name k and r = temp () in
       let rec args l k = match l with
         | []                                -> k []
         | (Prim.Number _, _, o)::l          ->
            numbers [o] (fun os -> args l (fun l -> k ((List.hd os, None)::l)))
         | (Prim.Table (kind,_), (i,_), o)::l ->
            let a = repr.array i in
            (* an array of numbers has the same elements when its header says what it contains *)
            if not (List.mem a.elements [Numbers kind; Dynamic]) then
              (Output.err_msg "%s: the elements of this array are not kept as in C." e.code; exit 1);
            args l (fun l -> k ((o, Some a)::l))
       in
       values (List.map snd vs) (fun os ->
         args (List.map2 (fun (a,v) o -> (a,v,o)) (List.combine e.args vs) os) (fun l ->
           Seq(Call_c(r, e, l), box (Prim.result Prim.u64 (Prim.Extern e)) x r (fun () -> return k (Loc x)))))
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

  and literal x a kd first l k =
    if !filling then (Output.err_msg "An array cannot be in a recursive value."; exit 1);
    let numb n = Cst (CNum(kd,n)) in
    let n = Int64.of_int (List.length l) in
    let rec put i l k = match l with
      | []    -> k ()
      | o::os ->
         give (elem_kind a) o (fun l ->
           Seq(Put_elem(Loc x, a, numb (Int64.of_int i), l), put (i+1) os k))
    in
    let elt_kind = match l with Num(k,_)::_ -> Some k | _ -> None in
    let known = List.filter_map (function Num(k,n) when elt_kind = Some k -> Some n | _ -> None) l in
    match (a.elements, elt_kind) with
    | ((Numbers _ | Dynamic), Some e) when n > 16L && List.length known = List.length l ->
       let c = if a.elements = Dynamic then Element [Cst (CMark e); Cst (CNum(e, 0L))] else Nothing in
       Seq(New_array(x, a, Index kd, numb n, numb first, c), Seq(Put_all(Loc x, a, e, known), k (Loc x)))
    | _ ->
    values l (fun os -> match (a.elements, os) with
      | (Dynamic, o::_) ->
         (* the first element gives the representation *)
         give Mixed o (fun l -> Seq(New_array(x, a, Index kd, numb n, numb first, Element l),
                                    put_all x a 0 os k))
      | _               ->
         Seq(New_array(x, a, Index kd, numb n, numb first, Nothing), put 0 os (fun () -> k (Loc x))))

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
         numbers [j] (fun l ->
           position_of_index a t (List.hd l) (fun j ->
             let (xs, next) = receive (elem_kind a) (read_kind a) x in
             Seq(Get_elem(List.map fst xs, a, t, j), next return)))
      | ((Set | Set_part), [t;j;v]) ->
         numbers [j] (fun l ->
           position_of_index a t (List.hd l) (fun j ->
             give (elem_kind a) v (fun l ->
               let set t l =
                 let copy = match update (List.hd vs) with
                   | None when o = Set_part ->
                      Output.err_msg "%s: a part of an array can only be updated in place."
                        (position_of node); exit 1
                   | None   -> Copy_array(x, a, t)
                   | Some _ -> Write(x, t, [])
                 in
                 Seq(copy, Seq(Put_elem(Loc x, a, j, l), return ())) in
               match l with
               | [p; r] ->
                  let (y, z) = (temp (), temp ()) in
                  Seq(Fit(y, z, t, p, r), set (Loc y) [Loc z; r])
               | _      -> set t l)))
      | (Modify, [t])           ->
         let copy = match update (List.hd vs) with
           | None   -> Copy_array(x, a, t)
           | Some _ -> Write(x, t, []) in
         Seq(copy, return ())
      | (Make, [lo;hi;v])       ->
         numbers [lo; hi] (fun l ->
           let (lo, hi, n) = (List.hd l, List.nth l 1, temp ()) in
           Seq(Size(n, kd, lo, hi),
             give (elem_kind a) v (fun l ->
               Seq(New_array(x, a, Index kd, Loc n, lo, Element l), return ()))))
      | (New, [t;lo;hi])        ->
         numbers [lo; hi] (fun l ->
           let (lo, hi, n) = (List.hd l, List.nth l 1, temp ()) in
           Seq(Size(n, kd, lo, hi),
           Seq(New_array(x, a, Index kd, Loc n, lo, Like t), return ())))
      (* the same block *)
      | ((Left | Right), [t;_]) -> Seq(Move(x, t), return ())
      | (Join, t::u::l)         ->
         numbers l (fun l -> Seq(Copy_part(x, a, t::u::l), return ()))
      | (Whole, t::l)           -> numbers l (fun l -> Seq(Copy_part(x, a, t::l), return ()))
      | ((Min | Max) , [t])     ->
         (* an empty array has the bounds 1 and 0 *)
         let n = temp () in
         let first k =
           if not a.first then k zero else
             let f = temp () in Seq(First(f, t), k (Loc f))
         in
         let r = temp () in
         let empty = Seq(Length(n, t),
           Join([(r,true)],
             If([(Zero (Loc n), Yield [if o = Min then one else zero])],
               first (fun f ->
                 if o = Min then Yield [f] else
                   prim Prim.Sub [Loc n; one] (fun m ->
                     prim Prim.Add [f; m] (fun m -> Yield [m])))),
             match a.index with
             | Some kd -> box kd x r return
             | None    ->
                mixed := M.add x (Loc r) !mixed; Seq(Index_mark(x, t), return ())))
         in
         empty
      | (In, [t;j;yes;no])      ->
         numbers [j] (fun l ->
           position_of_index a t (List.hd l) (fun j ->
             let n = temp () in
             Seq(Length(n, t),
             Seq(Prim(x, Prim.u64, Prim.Lt, [j; Loc n], Some (yes, no)), return ()))))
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
                              ; res = Word; pieces = None; from = Flow.Non; alloc = `Yes }))))))
             in
             ([arr; vname f], [j; i; m], If([(Zero (Loc m), Ret [Loc arr])], body)))
           in
           Seq(Size(n, kd, lo, hi),
             build k a (Index kd) (Loc n) lo (fun arr ->
               { fn = Direct g; args = [arr; f]; raws = [zero; lo; Loc n]
               ; res = Word; pieces = None; from = Flow.Non; alloc = `Yes })))
      | (Map, [f;t])            ->
         let b = repr.array (-i) in
         let n = temp () in
         let first t k =
           if not a.first then k zero else
             let f = temp () in Seq(First(f, t), k (Loc f))
         in
         let index t = match a.index with Some k -> Index k | None -> Same_index t in
         let element t j k =
           let y = new_var "x" in
           let (xs, next) = receive (elem_kind a) (read_kind a) (vname y) in
           Seq(Get_elem(List.map fst xs, a, t, j), next (fun () -> k y))
         in
         let g = loop i (fun g arr f ->
           let (src, j, m) = (temp (), temp (), temp ()) in
           let body = element (Loc src) (Loc j) (fun y ->
             apply_elem b node f y (fun o ->
               put_first arr b (index (Loc src)) j m (first (Loc src)) o (fun arr ->
                 prim Prim.Add [Loc j; one] (fun j ->
                   prim Prim.Sub [Loc m; one] (fun m ->
                     Tail { fn = Direct g; args = [arr; Loc (vname f); Loc src]
                          ; raws = [j; m]; res = Word; pieces = None; from = Flow.Non; alloc = `Yes })))))
           in
           ([arr; vname f; src], [j; m], If([(Zero (Loc m), Ret [Loc arr])], body)))
         in
         first t (fun lo ->
           Seq(Length(n, t),
             build k b (index t) (Loc n) lo (fun arr ->
               { fn = Direct g; args = [arr; f; t]; raws = [zero; Loc n]
               ; res = Word; pieces = None; from = Flow.Non; alloc = `Yes })))
      | _                       -> assert false)

  (* Build an array with a loop. If the representation is not known, the loop allocates
     the array when it has the first element, and starts with an empty one. *)
  and build k (a : Repr.array) index n lo call =
    let arr = temp () in
    let n = if a.elements = Dynamic then Cst (CNum(Prim.u64,0L)) else n in
    Seq(New_array(arr, a, index, n, lo, Nothing), result k Word (call (Loc arr)))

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
        funs := { name = g; params; raws; res = Word; pieces = None; env = false; where = g; code
                ; closed = None; lazy_ = NoLz; callcc = true; fresh = None; origin = None } :: !funs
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
      Tail { fn = Direct f; args = [s]; raws = [Loc m]; res = Word; pieces = None; from = Flow.Non; alloc = `Yes }))
    in
    let code = If([(Zero (Loc n), Ret [Loc (vname y)])], loop) in
    funs := { name = f; params = [vname y]; raws = [n]; res = Word; pieces = None; env = false; where = f; code
            ; closed = None; lazy_ = NoLz; callcc = true; fresh = None; origin = None } :: !funs

  and call k fn l o =
    let c = { fn = Runtime fn; args = [Cst (CCode (fun_name l)); o]; raws = []; res = Repr.Word; pieces = None
            ; from = Flow.Non; alloc = `Yes } in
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
    let last = fst (List.nth args (List.length args - 1)) in
    if Annots.has info.annots "const" last then not_const last;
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
      let call fn args alloc = { fn; args; raws; res = repr.result last; pieces = None; from = last; alloc } in
      let next c =
        if later = [] then result k (repr.value last) c else
          let x = temp () in
          let (l, next) = receive c.res Word x in
          Seq(Call(List.map fst l, c), next (fun () -> fn (fun k -> k (Loc x)) (Valu Unit) later))
      in
      match known n with
      | Some l when direct l ->
         let c = call (Direct (code_name l)) args (`Fun (code_name l)) in
         begin
           match t with
           | Valu(Var _ | Glob _) -> func (arity l.node) l; next c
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
    if Annots.has info.annots "erased" c && List.length bs > 1 then
      Annots.error info.annots (position_of (Ann (Annots.loc c)))
        "#erased, but the program needs this case analysis";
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
      funs := { name; params = []; raws = []; res = Repr.Word; pieces = None; env = false; where; code; closed = None
              ; lazy_ = NoLz; callcc = true; fresh = None; origin = None } :: !funs;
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
  let annots = check_calls info funs in
  let funs = Modcons.transform funs in
  annots funs; check_functions info sources funs;
  Annots.finish info.annots;
  let funs = Pieces.transform funs in
  let allocates = allocating funs in
  let is_env f = List.exists (fun g -> g.name = f && g.env) funs in
  let parallel = List.exists (fun f -> f.lazy_ = Parallel) funs in
  let has_hp f = allocates f || is_env f in
  let nums = Hashtbl.fold (fun c () l -> match c with
    | CNum(k,n) when not (List.mem (Repr.code k, n) l) -> (Repr.code k, n)::l
    | _                                 -> l) closures [] in
  let funs = add_last is_used funs in
  llvm_program allocates has_hp is_used parallel (index_bits info) nums !(info.externs) !statics funs (List.rev !main) ch
