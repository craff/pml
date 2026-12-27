(** Representation of the values: a place (variable, field, result...) contains raw
    machine integers if nothing else goes there. *)

open Ir

(** Places of the program. *)
type place =
  | Var_   of int                 (** variable *)
  | Glob_  of string
  | Result of int
  (** of the function with this argument, or value given to this continuation *)
  | Field  of Flow.t * string     (** of a record, or a constructor *)
  | Other  of int

type t =
  { field  : Flow.t -> string -> bool (** is this field a raw integer ? *)
  ; var    : var -> bool
  ; arg    : Flow.t -> bool
  (** is the argument of this function, or of this application, given as a raw integer ? *)
  ; result : Flow.t -> bool (** the same for the result, after this argument *) }

(** Last calls of a term, and is the result sometimes given by the runtime ? *)
let rec ends t = match t with
  | Appl(_,args)    -> ([fst (List.nth args (List.length args - 1))], false)
  | Let(_,_,t)      -> ends t
  | Case(_,_,bs)    ->
     let l = List.map (fun (_,_,t) -> ends t) bs in
     (List.concat_map fst l, List.exists snd l)
  | Save _ | Delm _ -> ([], true)
  | _               -> ([], false)

(** All the functions of an application must agree on the representation of the argument
    and of the result. For the result, a function also agrees with the ones that it calls
    at the end, because they use its frame. *)
let conventions info calls raw =
  let agree links test =
    let repr = components links in
    let (some, bad) = (Hashtbl.create 101, Hashtbl.create 101) in
    let fn k l =
      Hashtbl.replace some (repr k) ();
      if not (test l) then Hashtbl.replace bad (repr k) ()
    in
    Hashtbl.iter fn info.lams;
    fun k -> let k = repr k in Hashtbl.mem some k && not (Hashtbl.mem bad k)
  in
  let called = List.concat_map (fun a ->
    List.map (fun l -> (a, l.node)) (calls.funs a)) (nodes info.apps) in
  let last = Hashtbl.fold (fun k l links ->
    List.map (fun a -> (k,a)) (fst (ends l.body)) @ links) info.lams [] in
  let result l = l.laz = NoLz && raw (Result l.arg.id) && not (snd (ends l.body)) in
  let arg l = l.laz = NoLz && raw (Var_ l.arg.id) in
  (agree called arg, agree (last @ called) result)

let compute : info -> calls -> (Flow.t * Flow.t) list -> t =
  fun info calls links ->
  let next = Hashtbl.create 1001 in
  let flow p q = Hashtbl.add next p q in
  (* the fields used by the same projection have the same representation *)
  let same p q = flow p q; flow q p in
  let numbers = ref [] and others = ref [] in
  let number p = numbers := p :: !numbers in
  let other p = others := p :: !others in
  let fresh () = Other (new_id ()) in
  let link (k, u) = match (k, u) with
    | (Flow.Rec _    , Flow.Prj(_,l)) -> same (Field(k,l)) (Field(u,l))
    | (Flow.Con(_,c) , Flow.Cas _   ) -> same (Field(k,c)) (Field(u,c))
    | _                               -> ()
  in
  List.iter link links;
  let labels = Hashtbl.create 101 in
  let add (k,l) live = match k with
    | Flow.Rec _ when live -> Hashtbl.add labels (k, Layout.field info.layout k l) l
    | _                    -> ()
  in
  Hashtbl.iter add info.live.parts;
  (* [p] is the place where the value, or the result of the term, goes *)
  let rec valu p v = match v with
    | Var x     -> flow (Var_ x.id) p
    | Glob g    -> flow (Glob_ g.gname) p
    | Num _     -> number p
    | Unit      -> ()                               (* dead, or never read *)
    | Lam l     -> other p; term (Result l.arg.id) l.body
    | Con(k,_,v) ->
       let c = match k with Flow.Con(_,c) -> c | _ -> assert false in
       other p; Option.iter (valu (Field(k,c))) v
    | Rec(k,fs) ->
       other p; List.iter (fun (i,v) -> valu (Field(k, Hashtbl.find labels (k,i))) v) fs
  and term p t = match t with
    | Valu v       -> valu p v
    | Let(x,t,u)   -> term (Var_ x.id) t; term p u
    | Fix(x,v)     -> valu (Var_ x.id) v; flow (Var_ x.id) p
    | Appl(t,args) ->
       let arg _ (k,u) =
         let q = fresh () and r = fresh () in
         term q u;
         List.iter (fun l -> flow q (Var_ (l : lam).arg.id); flow (Result l.arg.id) r)
           (calls.funs k);
         r
       in
       term (fresh ()) t;
       flow (List.fold_left arg p args) p
    | Save l       ->
       other (Var_ (l : lam).arg.id); flow (Result l.arg.id) p; term p l.body
    | Delm l       -> term p l.body
    | Rest(x,t)    -> term (Result x.id) t
    | Proj(k,v,l)  -> valu (fresh ()) v; flow (Field(k,l)) p
    | Case(k,v,bs) ->
       let branch (c,y,t) =
         flow (Field(k,c)) (Var_ y.id);
         term p t
       in
       valu (fresh ()) v; List.iter branch bs
    | Oper(_,_,None)       -> number p
    | Oper(_,_,Some(t,f))  -> valu p t; valu p f
    | Clock(z,s)
    | Nat(_,z,s)           -> valu p z; valu p s
    | Prnt _ | Fail _      -> ()
  in
  List.iter (fun g -> term (Glob_ g.gname) g.gterm) !(info.defs);
  let reach ps =
    let seen = Hashtbl.create 1001 in
    let rec fn l = match l with
      | []                            -> ()
      | p::l when Hashtbl.mem seen p  -> fn l
      | p::l                          ->
         Hashtbl.add seen p ();
         fn (List.rev_append (Hashtbl.find_all next p) l)
    in
    fn ps; Hashtbl.mem seen
  in
  let (number, other) = (reach !numbers, reach !others) in
  let raw p = number p && not (other p) in
  let (arg, result) = conventions info calls raw in
  { field = (fun k l -> raw (Field(k,l))); var = (fun x -> raw (Var_ x.id)); arg; result }

(** {5 Positions in the blocks: the values, and then the raw integers} *)

type position =
  | Value of int
  | Raw   of int

type blocks =
  { sizes    : Flow.t -> int * int      (** of a record: values, raw integers *)
  ; position : Flow.t -> int -> position
  (** of a field of a record, from its position in [info.layout] *)
  ; read     : Flow.t -> bool * int option
  (** by a projection: is it raw, and its position if it is the same for all the records *)
  ; index    : string -> bool -> int    (** the position is modulo the number of fields *) }

let blocks : info -> (Flow.t * Flow.t) list -> t -> blocks = fun info links repr ->
  let part raw =
    let test (k, u) = match (k, u) with
      | (Flow.Rec _, Flow.Prj(_,l)) -> repr.field k l = raw
      | _                           -> false
    in
    Layout.compute (List.filter test links)
  in
  let (values, raws) = (part false, part true) in
  let size (p : Layout.t) k = try Hashtbl.find p.sizes k with Not_found -> 0 in
  let sizes k = (size values k, size raws k) in
  let positions = Hashtbl.create 101 in
  let add (k,l) live = match k with
    | Flow.Rec _ when live ->
       let p = if repr.field k l then Raw (fst (sizes k) + Layout.field raws k l)
               else Value (Layout.field values k l) in
       Hashtbl.replace positions (k, Layout.field info.layout k l) p
    | _                    -> ()
  in
  Hashtbl.iter add info.live.parts;
  let read = Hashtbl.create 101 in
  let add (k, u) = match (k, u) with
    | (Flow.Rec _, Flow.Prj(_,l)) ->
       let i = match Hashtbl.find positions (k, Layout.field info.layout k l) with
         | Value i | Raw i -> Some i in
       let i = match Hashtbl.find_opt read u with
         | Some (_, j) when i <> j -> None
         | _                       -> i
       in
       Hashtbl.replace read u (repr.field k l, i)
    | _                           -> ()
  in
  List.iter add links;
  { sizes
  ; position = (fun k i -> Hashtbl.find positions (k,i))
  ; read = Hashtbl.find read
  ; index = (fun l raw -> Layout.M.find l (if raw then raws else values).labels) }
