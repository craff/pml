(** Is [update] correct? Can the rest of the program still read what it changes?

    This is the algorithm of [UPDATE.md], with the same names and the same rules. *)

open Ir

(** Use this analysis instead of [Temporal] for the updates of records. *)
let decide = ref false

(** A function, or a definition ([lam = None]). *)
type body = { id : int; lam : lam option; name : string }

type pos = { body : body; at : int; branch : (int * int) list; loc : Flow.loc }

let compatible p q =
  not (List.exists (fun (c,b) ->
           match List.assoc_opt c q.branch with Some b' -> b <> b' | None -> false) p.branch)

(** The value given by a term. *)
type source =
  | Variable of var
  | Part     of var * string   (** field of a variable *)
  | Given    of int            (** result of the call at this time *)
  | New      of int * fields   (** block built at this time *)
  | Update   of int * var * fields (** the same for an update of this variable *)
  | Closure  of lam            (** function built here *)
  | Atom                       (** not a block *)
  | Unknown

and fields =
  | Record   of Flow.t * (int * source) list
  | Argument of source         (** of a constructor, when it is not a record *)

(** Section 4: where is a block, from a value? *)
type path = { exact : bool; fields : string list }

let whole  = { exact = true ; fields = [] }
let inside = { exact = false; fields = [] }

let max_path = 3

(** The argument of a constructor [C] is its field [C[]]. *)
let is_con l = l.[String.length l - 1] = ']'

(** A constructor and its record only count for one step. *)
let under l path =
  let rec cut n l = match l with
    | []                                      -> ([], true)
    | x::(y::_ as l) when is_con x && not (is_con y) -> next n x l
    | _::_ when n = 0                         -> ([], false)
    | x::l                                    -> next (n-1) x l
  and next n x l = let (l, all) = cut n l in (x::l, all) in
  let (fields, all) = cut max_path (l :: path.fields) in
  { exact = path.exact && all; fields }

(** What is read in a block. *)
type field =
  | Label of string
  | Index of Flow.t * int (** position in this record *)
  | Tag

type event =
  | Read  of source * field * Flow.t (** at this node *)
  | Call  of Flow.t        (** the argument is in [args] *)
  | Start of lam           (** task *)

type update =
  { value   : valu
  ; old     : var
  ; record  : var          (** the record of its constructor, if there is one *)
  ; here    : pos
  ; node    : Flow.t
  ; changes : (int * source) list
  ; con     : string option
  ; from    : Flow.loc     (** of the constructor or of the record *) }

type terms =
  { bodies  : (int, body) Hashtbl.t           (** from the variable of a function *)
  ; events  : (int * string, pos * event) Hashtbl.t
  ; apps    : (Flow.t, pos) Hashtbl.t         (** positions of an application *)
  ; made    : (int, pos) Hashtbl.t            (** where a function is built *)
  ; args    : (int, source) Hashtbl.t         (** argument of the call at a position *)
  ; before  : (int, pos) Hashtbl.t            (** previous argument of the same application *)
  ; calls   : (int, source) Hashtbl.t         (** function of the call at a position *)
  ; vars    : (int, var) Hashtbl.t
  ; bound   : (int, int * source) Hashtbl.t   (** body and value of a variable *)
  ; parts   : (int, var * string option) Hashtbl.t
  (** variable that is a field of another one, or its other name *)
  ; ends    : (int, source * pos) Hashtbl.t   (** results of a function *)
  ; sites   : (body * Flow.t * (int * source) list) list ref (** records built *)
  ; updates : update list ref
  ; saves   : bool ref }

let node_loc k = match Flow.source k with
  | Flow.(Lam l | App(l,_) | Rec l | Prj(l,_) | Con(l,_) | Cas l | Var(l,_) | Ann l) -> l
  | _ -> ("",0,0)

let terms : info -> terms = fun info ->
  let tbl () = Hashtbl.create 101 in
  let r = { bodies = tbl (); events = tbl (); apps = tbl (); made = tbl (); args = tbl ()
          ; before = tbl (); calls = tbl (); vars = tbl (); bound = tbl (); parts = tbl (); ends = tbl (); sites = ref []
          ; updates = ref []; saves = ref false } in
  let clock = ref 0 in
  let pos body branch loc = incr clock; { body; at = !clock; branch; loc } in
  let event p e = Hashtbl.add r.events (p.body.id, p.body.name) (p, e) in
  let rec root (x : var) = match Hashtbl.find_opt r.parts x.id with
    | Some (y, None) -> root y
    | _              -> x
  in
  (* the variable with the block of a constructor, from the one with its record *)
  let block x = match Hashtbl.find_opt r.parts (root x).id with
    | Some (y, Some l) when is_con l -> root y
    | _                              -> root x
  in
  let records = tbl () in (* variables of the records in the current branch *)
  let atoms = tbl () in (* variables that are not blocks in the current branch *)
  let is_atom c =
    let args = Hashtbl.fold (fun k v l -> match k with
      | Flow.Con(_,c') when c = c' -> v :: l
      | _                          -> l) info.cons [] in
    List.for_all ((=) None) args
  in
  (* to call just after the traversal of the term *)
  let rec value v = match v with
    | Var x when Hashtbl.mem atoms (root x).id -> Atom
    | Var x                       -> Variable x
    | Con(_,_,Some (Rec(k,fs) as v))
    | (Rec(k,fs) as v)            ->
       let fs = Record (k, List.map (fun (i,v) -> (i, value v)) fs) in
       (match List.assq_opt v !(info.updates) with
        | Some x ->
           let u = List.find (fun u -> u.value == v) !(r.updates) in
           Update (u.here.at, x, fs)
        | None   -> New (!clock, fs))
    | Con(_,_,Some v)             -> New (!clock, Argument (value v))
    | Con(_,_,None) | Num _ | Unit -> Atom
    | Lam l                       -> Closure l
    | _                           -> Unknown
  in
  let rec source t = match t with
    | Valu v          -> value v
    | Appl _          -> Given !clock
    | Proj(_,Var x,l) -> Part (x,l)
    | Let(_,_,t)      -> source t
    | Oper _          -> Atom
    | _               -> Unknown
  in
  let rec valu body br loc v =
    let record v fields node con from =
      List.iter (fun (_,v) -> valu body br loc v) fields;
      let fields = List.map (fun (i,v) -> (i, value v)) fields in
      r.sites := (body, node, fields) :: !(r.sites);
      match List.assq_opt v !(info.updates) with
      | None     -> ()
      | Some old ->
         let kept (i,s) = match s with
           | Variable x ->
              (match Hashtbl.find_opt r.parts (root x).id with
               | Some (y, Some l) ->
                  not (is_con l) && Layout.field info.layout node l = i
                  && (block y).id = (block old).id
               | _                -> false)
           | _          -> false
         in
         let (keeps, changes) = List.partition kept fields in
         let here = pos body br (node_loc node) in
         List.iter (fun (i,_) -> event here (Read (Variable old, Index (node,i), Flow.Var(from,"")))) keeps;
         let older (y : var) (x : var) = if x.id < y.id then x else y in
         let record = match Hashtbl.find_all records (root old).id with
           | []   -> old
           | x::l -> List.fold_left older x l
         in
         r.updates := { value = v; old; record; here; node; changes; con; from } :: !(r.updates)
    in
    match v with
    | Lam l                         ->
       let p = pos body br loc in
       Hashtbl.replace r.made l.arg.id p;
       Hashtbl.replace r.vars l.arg.id l.arg;
       if l.laz = Ast.Parallel then event p (Start l);
       let b = { id = l.arg.id; lam = Some l; name = l.fun_name } in
       Hashtbl.replace r.bodies b.id b;
       term ~last:true b [] (node_loc l.node) l.body
    | Con(Flow.Con(l,c),_,Some (Rec(k,fs) as v)) -> record v fs k (Some c) l
    | Con(_,_,Some v)               -> valu body br loc v
    | Rec(k,fs)                     -> record v fs k None (node_loc k)
    | Tab(_,_,_,l)                  -> List.iter (valu body br loc) l
    | Con(_,_,None) | Var _ | Glob _ | Num _ | Unit -> ()
  (* [last]: the result is the one of the function *)
  and term ?(last=false) body br loc t =
    parts ~last body br loc t;
    match t with
    | Let _ | Case _ | Save _ | Delm _ | Rest _ -> ()
    | _ -> if last then let s = source t in Hashtbl.add r.ends body.id (s, pos body br loc)
  and parts ~last body br loc t = match t with
    | Valu v         -> valu body br loc v
    | Appl(t,l)      ->
       (* the arguments are evaluated from right to left, then the function *)
       let arg (k,u) l = term body br loc u; (k, source u) :: l in
       let l = List.fold_right arg l [] in
       term body br loc t;
       let f = source t in
       let app previous (k,s) =
         let p = pos body br (node_loc k) in
         Hashtbl.replace r.calls p.at f;
         Option.iter (Hashtbl.replace r.before p.at) previous;
         Hashtbl.replace r.args p.at s; Hashtbl.add r.apps k p; event p (Call k); Some p
       in
       ignore (List.fold_left app None l)
    | Let(x,t,u)     ->
       term body br loc t;
       (match t with
        | Valu(Var y)     -> Hashtbl.replace r.parts x.id (y, None)
        | Proj(_,Var y,l) -> Hashtbl.replace r.parts x.id (y, Some l)
        | _               -> ());
       Hashtbl.replace r.vars x.id x;
       Hashtbl.replace r.bound x.id (body.id, source t);
       term ~last body br loc u
    | Fix(_,v)       -> valu body br loc v
    | Save l         -> r.saves := true; term ~last body br loc l.body
    | Delm l         -> term ~last body br loc l.body
    | Rest(_,t)      -> term ~last body br loc t
    | Proj(k,v,l)    ->
       valu body br loc v;
       event (pos body br (node_loc k)) (Read (value v, Label l, k))
    | Case(k,v,bs)   ->
       valu body br loc v;
       let s = value v in
       let p = pos body br (node_loc k) in
       event p (Read (s, Tag, k));
       let branch i (c,(x : var),t) =
         Hashtbl.replace r.vars x.id x;
         let br = (p.at,i) :: br in
         match v with
         | Var y ->
            Hashtbl.replace r.parts x.id (y, Some (c ^ "[]"));
            let y = (root y).id in
            Hashtbl.add records y x;
            if is_atom c then Hashtbl.add atoms y ();
            term ~last body br loc t;
            if is_atom c then Hashtbl.remove atoms y;
            Hashtbl.remove records y
         | _     -> term ~last body br loc t
       in
       List.iteri branch bs
    | Arr(_,_,_,vs,k) ->
       List.iter (valu body br loc) vs;
       let p = pos body br (node_loc k) in
       Hashtbl.add r.apps k p; event p (Call k)
    | Oper(_,_,vs,_) -> List.iter (valu body br loc) vs
    | Nat(v,_,_)     -> valu body br loc v
    | Prnt _ | Clock _ | Fail _ -> ()
  in
  List.iter (fun g -> term { id = 0; lam = None; name = g.gname } [] ("",0,0) g.gterm)
    !(info.defs);
  r

(** {5 Access to the terms and to the flow} *)

(** Calls of a function. For a task, this is its creation. *)
let callers : info -> terms -> lam -> pos list = fun info terms l ->
  if l.laz = Ast.Parallel then Hashtbl.find_all terms.made l.arg.id
  else List.concat_map (Hashtbl.find_all terms.apps) (info.users l.node)

(** Number of arguments given after the one of [f] to reach [b], for a function with several
    arguments. *)
let depth : body -> lam -> int option = fun b f ->
  let rec fn n (f : lam) = match (b.lam, f.body) with
    | (Some l, _) when f == l -> Some n
    | (_, Valu(Lam f))        -> fn (n+1) f
    | _                       -> None
  in
  fn 0 f

(** The same for a variable, if it is an argument. *)
let argument : terms -> body -> int -> int option = fun terms b x ->
  match Hashtbl.find_opt terms.bodies x with
  | Some { lam = Some f; _ } -> depth b f
  | _                        -> None

(** Is the function of the call at this time a closure built in the same activation [b]? *)
let is_local : terms -> body -> int -> bool = fun terms b at ->
  let rec fn s = match s with
    | Closure _  -> true
    | Variable x ->
       (match (Hashtbl.find_opt terms.parts x.id, Hashtbl.find_opt terms.bound x.id) with
        | (Some (y, None), _)               -> fn (Variable y)
        | (None, Some (id,s)) when id = b.id -> fn s
        | _                                 -> false)
    | _          -> false
  in
  match Hashtbl.find_opt terms.calls at with Some s -> fn s | None -> false

(** The [n]-th argument before the one of the call at this time. *)
let rec given : terms -> int -> int -> source = fun terms n at ->
  if n = 0 then Option.value (Hashtbl.find_opt terms.args at) ~default:Unknown
  else match Hashtbl.find_opt terms.before at with
    | Some p -> given terms (n-1) p.at
    | None   -> Unknown

(** {5 Sections 4 and 5} *)

type prim =
  | Fresh    of int        (** block built at this time, or during this call *)
  | Shared   of int        (** block built by this lazy value or this task, which runs once *)
  | From     of int * path (** in an argument or a captured variable *)
  | Captured of int * path (** in a variable of another activation *)
  | Top

(** {5 Which construction?} *)

(** All the constructions that may build versions of the same block have the same class. *)
type classes =
  { find : update -> Flow.t
  ; all  : Flow.t -> Flow.t list        (** constructions of a class *)
  ; may  : Flow.t -> prim -> bool       (** may this place be a block of this class? *)
  ; read : Flow.t -> Flow.t list }      (** classes of the blocks that are read at this node *)

let classes : info -> terms -> classes = fun info terms ->
  let tbl () = Hashtbl.create 101 in
  let is_block k = match k with Flow.Rec _ | Flow.Con _ -> true | _ -> false in
  let nodes = List.filter is_block (List.of_seq (Hashtbl.to_seq_keys info.live.nodes)) in
  let sons = tbl () and flow = tbl () and at = tbl () in
  let used = tbl () in
  let add k u = match u with
    | Flow.Var(l,_) -> Hashtbl.add flow l k
    | _             -> Hashtbl.add used (Flow.source u) k
  in
  List.iter (fun k -> Hashtbl.add at (node_loc k) k; List.iter (add k) (info.users k)) nodes;
  (* a son may be a variable, for all the values that reach it *)
  let fields = tbl () in
  let add k l s = Hashtbl.add sons k s; Hashtbl.add fields (k,l) s in
  let son (k,l) s = match s with
    | Flow.Var(x,_) when is_block k -> List.iter (add k l) (Hashtbl.find_all flow x)
    | _ when is_block k && is_block s -> add k l s
    | _                             -> ()
  in
  Hashtbl.iter son info.live.sons;
  let parent = tbl () in
  let rec find k = match Hashtbl.find_opt parent k with None -> k | Some k -> find k in
  let union k l = let (k, l) = (find k, find l) in if k <> l then Hashtbl.replace parent k l in
  let record k = match k with
    | Flow.Con _ -> List.iter (function Flow.Rec _ as r -> union k r | _ -> ()) (Hashtbl.find_all sons k)
    | _          -> ()
  in
  List.iter record nodes;
  let node u = Flow.source u.node in
  let update u =
    List.iter (union (node u)) (Hashtbl.find_all at u.from @ Hashtbl.find_all flow u.from) in
  List.iter update !(terms.updates);
  (* what is reached from these constructions, by the steps that satisfy [test] *)
  let reach test ks =
    let seen = tbl () in
    let rec fn k =
      if not (Hashtbl.mem seen k) then
        (Hashtbl.add seen k (); if test k then List.iter fn (Hashtbl.find_all sons k))
    in
    List.iter fn ks; List.of_seq (Hashtbl.to_seq_keys seen)
  in
  (* a record with one live field is replaced by this field *)
  let values ks = reach info.single (List.sort_uniq compare ks) in
  let record_of k = match k with
    | Flow.Con(_,c) -> values (Hashtbl.find_all fields (k,c))
    | _             -> [k]
  in
  let step ks l =
    if is_con l then
      let c = String.sub l 0 (String.length l - 2) in
      let arg k = match k with
        | Flow.Con(_,d) when d = c -> k :: Hashtbl.find_all fields (k,c)
        | Flow.Con _               -> []
        | _                        -> [k]
      in
      values (List.concat_map arg ks)
    else
      values (List.concat_map (fun k -> Hashtbl.find_all fields (k,l)) (List.concat_map record_of ks))
  in
  let cache = tbl () in
  let holds x path = match Hashtbl.find_opt cache (x, path) with
    | Some r -> r
    | None   ->
       let r = match Hashtbl.find_opt terms.bodies x with
         | Some { lam = Some l; _ } ->
            let ks = List.fold_left step (values (Hashtbl.find_all flow (node_loc l.node))) path.fields in
            let ks = if path.exact then ks else
                       reach (fun _ -> true) (List.concat_map (Hashtbl.find_all sons) ks) in
            Some (List.sort_uniq compare (List.map find ks))
         | _                        -> None
       in
       Hashtbl.add cache (x, path) r; r
  in
  let may c p = match p with
    | From(x,p) | Captured(x,p) ->
       (match holds x p with Some cs -> List.mem c cs | None -> true)
    | Fresh _ | Shared _ | Top  -> true
  in
  let reads = tbl () in
  let read k = match Hashtbl.find_opt reads k with
    | Some cs -> cs
    | None    ->
       let ks = match k with
         | Flow.Var(l,_) -> Hashtbl.find_all flow l
         | _             -> Hashtbl.find_all used (Flow.source k)
       in
       let cs = List.sort_uniq compare (List.map find ks) in
       Hashtbl.add reads k cs; cs
  in
  { read; find = (fun u -> find (node u)); all = (fun c -> List.filter (fun k -> find k = c) nodes); may }

(** The result of a call or of the update, in the frame where we ask the question. *)
type result =
  | Any                    (** nothing special *)
  | Hidden of int          (** it does not contain any old version *)
  | Out    of int * prim list (** it may contain these ones *)

(** The first argument is the class of the block: the other blocks are forgotten. *)
type tools =
  { expand : Flow.t -> body -> result -> source * path -> prim list
  ; captured : Flow.t -> body -> result -> bool -> int -> path -> prim list
  (** a variable captured by a function, for a call that is local or not *)
  ; same   : Flow.t -> body -> result -> source * path -> source * path -> bool
  ; prims  : Flow.t -> body -> prim -> prim -> bool
  ; callees : Flow.t -> lam list
  ; reads  : Flow.t -> lam -> (prim * field) list
  ; tasks  : Flow.t -> lam -> (prim * field) list (** by the tasks that are started *)
  ; import : Flow.t -> body -> result -> int -> prim -> prim list
  (** from a function to the caller, for a call at this time *) }

(** A block built by a function, for its callers. *)
let leave : lam -> prim -> prim = fun l p -> match p with
  | Fresh _ when l.laz <> Ast.NoLz -> Shared l.arg.id
  | _                              -> p

(** All the relations are least fixpoints: a wrong answer during the computation is only an
    answer that is not known yet, and [stable] computes everything again. *)
let tools : info -> terms -> classes -> tools * ((unit -> bool) -> bool) = fun info terms classes ->
  let tbl () = Hashtbl.create 101 in
  let changed = ref false in
  let round = tbl () in
  let sets = tbl () and facts = tbl () in
  (* a set, or a relation, computed once in each round *)
  let set key fn =
    let old = Option.value (Hashtbl.find_opt sets key) ~default:[] in
    if Hashtbl.mem round (`Set key) then old else
      begin
        Hashtbl.add round (`Set key) ();
        let r = List.sort_uniq compare (old @ fn ()) in
        if r <> old then (changed := true; Hashtbl.replace sets key r);
        r
      end
  in
  let fact key fn =
    let old = Hashtbl.mem facts key in
    if old || Hashtbl.mem round (`Fact key) then old else
      begin
        Hashtbl.add round (`Fact key) ();
        let r = fn () in
        if r then (changed := true; Hashtbl.replace facts key ());
        r
      end
  in
  let rec stable fn =
    changed := false; Hashtbl.reset round;
    let r = fn () in
    if !changed && not r then stable fn else r
  in
  let callees =
    let t = tbl () in
    Hashtbl.iter (fun _ b -> match b.lam with
        | None   -> ()
        | Some l -> List.iter (fun k -> Hashtbl.add t k l) (info.users l.node)) terms.bodies;
    Hashtbl.find_all t
  in
  let call_node = tbl () in
  Hashtbl.iter (fun k (p : pos) -> Hashtbl.replace call_node p.at k) terms.apps;
  let is_label l = Layout.M.mem l info.layout.labels in
  let at k l i = is_label l && Layout.field info.layout k l = i in
  let starts_con path = match path.fields with l::_ -> is_con l | [] -> false in
  let inner path = { path with fields = List.tl path.fields } in
  let rec expand c b res (src, path) : prim list = match src with
    | Atom                                     -> []
    | Closure _
    | Unknown                                  -> [Top]
    | Part (x,l)                               -> expand c b res (Variable x, under l path)
    (* a constructor and its record are one block *)
    | New (t, Argument s) when path = whole    -> Fresh t :: expand c b res (s, whole)
    | New (t,_) when path = whole              -> [Fresh t]
    | Update (t,x,fs)                          ->
       let old () =
         if path = whole then expand c b res (Variable x, whole)
         else if starts_con path then expand c b res (src, inner path)
         else List.concat_map (expand c b res) (content fs path)
       in
       result res t old
    | New (_, Record _) when starts_con path   -> expand c b res (src, inner path)
    | New (_,fs)                               -> List.concat_map (expand c b res) (content fs path)
    | Given t                                  ->
       result res t (fun () -> results c b res t path)
    | Variable x                               ->
       match Hashtbl.find_opt terms.parts x.id with
       | Some (y, None)                -> expand c b res (Variable y, path)
       | Some (y, Some l)              -> expand c b res (Variable y, under l path)
       | None                          ->
          match Hashtbl.find_opt terms.bound x.id with
          | Some (id, src) when id = b.id -> expand c b res (src, path)
          | _                             ->
             let p = From (x.id, path) in if classes.may c p then [p] else []
  and result res t fn = match res with
    | Hidden u    when u = t -> []
    | Out (u, ps) when u = t -> ps @ fn ()
    | _                      -> fn ()
  and content fs path =
    let deep s = [(s, whole); (s, inside)] in
    match (fs, path.fields) with
    | (Argument s, l::rest) -> [(s, if is_con l then { path with fields = rest } else path)]
    | (Argument s, [])      -> deep s
    | (Record(_,fs), [])    -> List.concat_map (fun (_,s) -> deep s) fs
    | (Record(k,fs), l::rest) ->
       List.concat_map (fun (i,s) -> if at k l i then [(s, { path with fields = rest })] else []) fs
  and results c b res t path =
    match callees (Hashtbl.find call_node t) with
    | [] -> [Top]
    | ls ->
       let one (l : lam) =
         let all () =
           let b = Hashtbl.find terms.bodies l.arg.id in
           List.concat_map (fun (s,_) -> expand c b Any (s,path)) (Hashtbl.find_all terms.ends l.arg.id)
         in
         let prims = set (`Results (c, l.arg.id, path)) (fun () -> List.map (fun p -> `P p) (all ())) in
         List.concat_map (function `P p -> import c b res t (leave l p) | _ -> []) prims
       in
       List.concat_map one ls
  and import c b res t p = if not (classes.may c p) then [] else match p with
    | Top            -> [Top]
    | Fresh _        -> [Fresh t]
    | Shared _
    | Captured _     -> [p]
    | From (x, path) ->
       (* the function which is called: the one with this variable in its arguments *)
       let find (l : lam) = argument terms (Hashtbl.find terms.bodies l.arg.id) x in
       match List.filter_map find (callees (Hashtbl.find call_node t)) with
       | []   -> captured c b res (is_local terms b t) x path
       | n::_ -> expand c b res (given terms n t, path)
  and captured c b res local x path =
    if not local then [Captured (x, path)] else
      match Hashtbl.find_opt terms.vars x with
      | Some x -> expand c b res (Variable x, path)
      | None   -> [Top]
  in
  let rec normal b (src, path) = match src with
    | Part (x,l) -> normal b (Variable x, under l path)
    | Variable x ->
       (match (Hashtbl.find_opt terms.parts x.id, Hashtbl.find_opt terms.bound x.id) with
        | (Some (y, None), _)                 -> normal b (Variable y, path)
        | (Some (y, Some l), _)               -> normal b (Variable y, under l path)
        | (None, Some (id, (Given _ | Variable _ | Part _ as s))) when id = b.id -> normal b (s, path)
        | _                                   -> (src, path))
    | _          -> (src, path)
  in
  (* [c] is the class of the block *)
  let rec same c b res x y =
    let (x, y) = (normal b x, normal b y) in
    match (fst x, fst y) with
    | (Variable u, Variable v) when u == v                  -> same_path c (snd x) (snd y)
    | (Given t, Given u) when t = u && other res t          -> same_path c (snd x) (snd y)
    | _                                                     ->
       let (ps, qs) = (expand c b res x, expand c b res y) in
       List.exists (fun p -> List.exists (prims c b p) qs) ps
  and other res t = match res with Hidden u | Out (u,_) -> u <> t | Any -> true
  and prims c b p q = classes.may c p && classes.may c q && match (p, q) with
    | (Top, _) | (_, Top)            -> true
    | (Fresh t, Fresh u)             -> t = u
    | (Captured _, _) | (_, Captured _) -> true
    | (Shared l, Shared m)           -> l = m
    | (Fresh _, _) | (_, Fresh _)    -> false
    | (Shared _, _) | (_, Shared _)  -> true
    | (From(x,p), From(y,q)) when x = y -> same_path c p q
    | (From(x,p), From(y,q))         ->
       match (argument terms b x, argument terms b y, b.lam) with
       | (Some n, Some m, Some l) ->
          fact (`Arguments (c, b.id, n, p, m, q)) (fun () ->
              List.exists (fun (r : pos) ->
                  same c r.body Any (given terms n r.at, p) (given terms m r.at, q))
                (callers info terms l))
       | _                        -> true
  and same_path c p q =
    let rec fn us vs = match (us, vs) with
      (* the argument of a constructor may be a record in the same block *)
      | ([]   , l::vs) when p.exact && is_con l        -> fn [] vs
      | (l::us, []   ) when q.exact && is_con l        -> fn us []
      | ([]   , []   )                                 -> p.exact = q.exact || cyclic c
      | ([]   , _    )                                 -> not p.exact || cyclic c
      | (_    , []   )                                 -> not q.exact || cyclic c
      | (l::us, m::vs) when l = m                      -> fn us vs
      | (l::us, m::_ ) when is_con l && not (is_con m) -> fn us vs
      | (l::_ , m::vs) when is_con m && not (is_con l) -> fn us vs
      | (l::_ , m::_ )                                 -> is_con l || twice c (min l m) (max l m)
    in
    fn p.fields q.fields
  (* rule 4 *)
  and twice c l m =
    let site (b, k, fs) =
      let one l = List.filter (fun (i,_) -> at k l i) fs in
      List.exists (fun (i,s) -> List.exists (fun (j,t) -> i <> j && overlap c b s t) (one m)) (one l)
    in
    fact (`Twice (c,l,m)) (fun () -> List.exists site !(terms.sites))
  and overlap c b s t =
    List.exists (fun (p,q) -> same c b Any (s,p) (t,q))
      [whole, whole; whole, inside; inside, whole; inside, inside]
  (* rule 5 *)
  and cyclic c =
    fact (`Cyclic c) (fun () ->
        List.exists (fun u -> classes.find u = c && old_inside c u) !(terms.updates))
  and old_inside c u =
    let one (_,s) =
      List.exists (fun p -> same c u.here.body Any (Variable u.old, whole) (s,p)) [whole; inside]
    in
    List.exists one u.changes
  in
  (* section 5 *)
  let rec reads c (l : lam) = items `Reads c l
  and tasks c (l : lam) = items `Tasks c l
  and items kind c (l : lam) =
    let b = Hashtbl.find terms.bodies l.arg.id in
    let up b t start (p,f) = match p with
      | From (x,path) when start -> List.map (fun p -> (p,f)) (captured c b Any true x path)
      | _                        -> List.map (fun p -> (p,f)) (import c b Any t p)
    in
    let event ((p : pos), e) = match e with
      | Read (s,f,k) when kind = `Reads && List.mem c (classes.read k) ->
         List.map (fun p -> (p,f)) (expand c b Any (s,whole))
      | Read _                        -> []
      | Start l                       -> List.concat_map (up b p.at true) (reads c l)
      | Call k                        ->
         List.concat_map (fun l -> List.concat_map (up b p.at false) (items kind c l)) (callees k)
    in
    let all () =
      let l = List.concat_map event (Hashtbl.find_all terms.events (b.id, b.name)) in
      List.map (fun i -> `I i) (List.filter (function (Fresh _, _) -> false | _ -> true) l)
    in
    List.filter_map (function `I i -> Some i | _ -> None) (set (`Items (kind, c, l.arg.id)) all)
  in
  ({ expand; captured; same; prims; callees; reads; tasks; import }, stable)

(** {5 Section 6} *)

type verdict = Accepted | Refused of string * Flow.loc * Flow.loc

exception Refuse of string * pos * pos

(** Place of the old block in a frame. *)
type place = Local of source * path | Outside of prim

let analyse : info -> (update * verdict) list = fun info ->
  let terms = terms info in
  let classes = classes info terms in
  let (t, stable) = tools info terms classes in
  let one u =
    let c = classes.find u in
    let changes = List.map fst u.changes in
    let tag = List.exists (function
      | Flow.Con(_,c) as k -> u.con <> Some c && List.exists ((<>) None) (Hashtbl.find_all info.cons k)
      | _                  -> false) (classes.all c) in
    let changed f = match f with
      | Tag        -> tag
      | Label l    -> Layout.M.mem l info.layout.labels
                      && List.mem (Layout.field info.layout u.node l) changes
      | Index(_,i) -> List.mem i changes
    in
    let name f = match f with
      | Label l     -> l
      | Tag         -> "the constructor"
      | Index (_,i) ->
         let l = Layout.M.filter (fun l _ -> Layout.field info.layout u.node l = i) info.layout.labels in
         if Layout.M.cardinal l = 1 then fst (Layout.M.choose l) else "a kept field"
    in
    let prims b place = match place with
      | Local (s,p) -> t.expand c b Any (s,p)
      | Outside p   -> [p]
    in
    let same b res place (s,p) = match place with
      | Local (s',p') -> t.same c b res (s',p') (s,p)
      | Outside q     -> List.exists (t.prims c b q) (t.expand c b res (s,p))
    in
    let seen = Hashtbl.create 101 in
    let rec check (p : pos) place out =
      if not (Hashtbl.mem seen (p.at, place, out)) then
        begin
          Hashtbl.add seen (p.at, place, out) ();
          let b = p.body in
          let old = prims b place in
          let res = if out then Out (p.at, old) else Hidden p.at in
          (* 1 *)
          let found q (i,f) =
            if changed f && List.exists (fun o -> t.prims c b o i) old then
              raise (Refuse (name f, p, q))
          in
          let item q (i,f) =
            let is = match i with From _ | Fresh _ -> t.import c b res q.at i | _ -> [i] in
            List.iter (fun i -> found q (i,f)) is
          in
          let event (q, e) =
            let after = q.at > p.at && compatible p q in
            match e with
            | Read (s,f,k) when after ->
               if List.mem c (classes.read k) && changed f && same b res place (s,whole)
               then raise (Refuse (name f, p, q))
            | Read _                -> ()
            | Start l               ->
               if compatible p q then
                 List.iter (fun (i,f) -> match i with
                     | From(x,path) -> List.iter (fun i -> found q (i,f)) (t.captured c b res true x path)
                     | _            -> item q (i,f)) (t.reads c l)
            | Call k                ->
               if after then List.iter (fun l -> List.iter (item q) (t.reads c l)) (t.callees k)
               else if compatible p q then List.iter (fun l -> List.iter (item q) (t.tasks c l)) (t.callees k)
          in
          List.iter event (Hashtbl.find_all terms.events (b.id, b.name));
          (* 2 *)
          let gives (s, (q : pos)) =
            q.at > p.at && compatible p q && (same b res place (s,whole) || same b res place (s,inside)) in
          let out' = List.exists gives (Hashtbl.find_all terms.ends b.id) in
          (* 3 *)
          match b.lam with
          | None   -> ()
          | Some l ->
             let up o =
               let calls = callers info terms l in
               match o with
               | From(x,path) ->
                  (match argument terms b x with
                   | Some n -> List.iter (fun (q : pos) -> check q (Local (given terms n q.at, path)) out') calls
                   | None   ->
                      let place (q : pos) =
                        if l.laz = Ast.Parallel || is_local terms q.body q.at
                        then Local (Variable (Hashtbl.find terms.vars x), path)
                        else Outside (Captured(x,path))
                      in
                      List.iter (fun q -> check q (place q) out') calls)
               | Fresh _      ->
                  let outside (q : pos) = match leave l o with
                    | Fresh _ -> Outside (Fresh q.at)
                    | o       -> Outside o
                  in
                  if out' then List.iter (fun q -> check q (outside q) true) calls
               | Shared _
               | Captured _
               | Top          -> List.iter (fun q -> check q (Outside o) out') calls
             in
             List.iter up old
        end
    in
    let refused = ref None in
    let run () =
      Hashtbl.reset seen;
      let out = List.exists (fun (_,s) ->
                    List.exists (fun p -> t.same c u.here.body Any (Variable u.old, whole) (s,p)) [whole; inside])
                  u.changes in
      try check u.here (Local (Variable u.old, whole)) out; false
      with Refuse (s,p,q) -> refused := Some (s,p,q); true
    in
    if !(terms.saves) then (u, Refused ("a continuation is saved", u.from, u.from)) else
    if stable run then
      match !refused with
      | Some (s,p,q) -> (u, Refused (s, p.loc, q.loc))
      | None         -> assert false
    else (u, Accepted)
  in
  List.map one !(terms.updates)
