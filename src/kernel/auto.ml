(** Search of a proof for the automatic prover, using the basic ideas of the
    algorithm of Davis and Putnam. The search is done in the pool. What depends
    upon typing is given by the type [problem]. The proof is typed afterward:
    see [auto_prove] in [Typing]. *)

open Extra
open Bindlib
open Ptr
open Sorts
open Pos
open Ast
open Output
open Compare
open Pool_print
open Equiv

let log_aut = Log.register 'a' (Some "aut") "automatic proving informations"
let log_aut = Log.(log_aut.p)

(** {6 Blocked evaluations} *)

(** Blocked evaluations: a totality or a case analysis is needed. *)
type blocked =
  | BTot of int * Ptr.t * term
  | BCas of int * Ptr.t * term * A.key list * case_kind

and case_kind =
  | Enum   (** no constructor has an argument *)
  | Result (** result of a computation that needs a case on another value *)
  | Other

let eq_blocked : blocked -> blocked -> bool =
  fun b1 b2 ->
    match (b1, b2) with
    | (BTot(_,pt,e)  , BTot(c,pu,f)  ) -> eq_expr e f
    | (BCas(_,pt,e,_,_), BCas(c,pu,f,_,_)) -> eq_expr e f
    | (_             , _             ) -> false

(* Search a vwit or a projection equal to a given term in the pool. The best
   candidates come first. *)
let term_vwit : term -> pool -> Ptr.t * (Ptr.t * term) list = fun t po ->
  log_gph "term_vwit: %a" Print.ex t;
  let (pt, po) = add_term true true po t in
  let fn (p,t) = eq_ptr po p pt in
  let l = List.find_all fn po.os in
  if l <> [] then (pt, List.sort cmp_orig l) else
  try
      let is_appl = function TN_Appl _ | TN_Proj _ -> true | _ -> false in
      let ls = List.find_all (fun (v',nn) ->
                   eq_ptr po (Ptr.T_ptr v') pt && is_appl nn) po.ts
      in
      let rec gn l =
        match l with
        | [] -> raise Not_found
        | (v',nn)::ls ->
           try
             log_gph "get_orig fn found node %a %a" TPtr.print v' print_t_node nn;
             match nn with
             | TN_Appl(u1,u2,l) ->
                let u1 = none (TPtr u1) in
                let u2 = none (TPtr u2) in
                (pt, [Ptr.T_ptr v', none (Appl(u1, u2,l))])
             | TN_Proj(u1,l) ->
                (* Need to build projection of a term, not a valu to
                   be able to find an original term *)
                (pt, [Ptr.T_ptr v', unbox (t_proj no_pos
                                             (box (none (Valu (none (VPtr u1)))))
                                             [no_pos, l])])
             | _ -> assert false
           with
             Not_found -> gn ls
      in
      gn ls
    with Not_found -> (* try to find a parent record for projection *)
      let par = parents pt po in
      let is_reco k v acc =
        match k with KV_Reco l -> (v, l) :: acc | _ -> acc
      in
      let ls = MapKey.fold is_reco par [] in
      let rec gn = function
        | [] -> raise Not_found
        | (us,l)::ls ->
           try
             let good x acc =
               match (x,acc) with (_          , Some _) -> acc
                                | (Ptr.V_ptr x, None  ) -> Some x
                                | _                     -> None
             in
             let u = match PtrSet.fold good us None with
                 None -> raise Not_found
               | Some u -> u
             in
             (pt, [Ptr.V_ptr u, none (Proj (none (VPtr u), none l))])
           with Not_found -> gn ls
      in gn ls

(* Search a vwit or a projection equal to a given valu in the pool *)
let valu_vwit : valu -> pool -> Ptr.t * (Ptr.t * valu) list = fun t po ->
  log_gph "valu_vwit: %a" Print.ex t;
  let (pt, po) = add_valu true po t in
  let fn (p,t) =
    eq_ptr po p (Ptr.V_ptr pt) &&
      (match (Norm.repr t).elt with Valu _ -> true
                                  | _      -> false)
  in
  let l = List.find_all fn po.os in
  let fn (p,t) = match (Norm.repr t).elt with
    | Valu v -> (p,v)
    | _      -> assert false
  in
  (Ptr.V_ptr pt, List.map fn (List.sort cmp_orig l))


(** test is a node is a nobox value *)
let test_value : Ptr.t -> pool -> bool = fun p po ->
  let p = find p po in
  match p with
    | Ptr.V_ptr(v) -> is_nobox p po
    | Ptr.T_ptr(_) -> false

(** Try to get the list of cases from the type in a VWit to limit
    the cases in auto, and test if no constructor has an argument. *)
let get_cases : Ptr.v_ptr -> pool -> (A.key list * bool) option = fun pv po ->
  let is_vwit = function VN_VWit _ -> true | _ -> false in
  let l = List.find_all (fun (v',nn) ->
              eq_ptr po (Ptr.V_ptr v') (Ptr.V_ptr pv)
              && is_vwit nn) po.vs in
  let rec gn = function
    | []                   -> None
    | (_, VN_VWit(e)) :: l ->
       let (_,a,_) = !(e.valu) in
       let rec fn a =
         match (Norm.whnf a).elt with
         | HDef(_,d) -> fn d.expr_def
         | DSum(s,_) ->
            let rec is_unit a = match (Norm.whnf a).elt with
              | Prod(m,_)             -> A.is_empty m
              | Memb(_,a) | Rest(a,_) -> is_unit a
              | _                     -> false
            in
            Some(A.keys s, A.for_all (fun _ (_,a) -> is_unit a) s)
         | FixM(s,_,b,l) -> fn (apply_args (bndr_term b) l)
         | FixN(s,_,b,l) -> fn (apply_args (bndr_term b) l)
         | Memb(_,a) -> fn a
         | Rest(a,_) -> fn a
         | Impl(_,a) -> fn a
         | Univ(s,b) -> fn (bndr_term b)
         | Exis(s,b) -> fn (bndr_term b)
         | _         -> gn l
       in
       fn a
    | _ -> assert false
  in gn l

(** get one original term from the pool or their applications/projections. *)
let get_orig : Ptr.t -> pool -> int * term =
  fun p po ->
    let age = ref (-1) in
    let busy = ref [] in
    (* use the first candidate whose pointers all have an original term *)
    let read : type a b. (a -> b) -> Ptr.t * (Ptr.t * a) list -> b =
      fun f (p0, l) ->
        if List.exists (eq_ptr po p0) !busy then raise Not_found;
        let save_age = !age and save_busy = !busy in
        busy := p0 :: save_busy;
        let rec fn = function
          | []         -> busy := save_busy; raise Not_found
          | (p,v) :: l ->
             age := max save_age (ptr_adr p);
             try let r = f v in busy := save_busy; r
             with Not_found -> fn l
        in
        fn l
    in
    let open Mapper in
    let mapper : type a. recall -> a ex loc -> a ebox = fun r t ->
      match t.elt with
      | UWit _ | EWit _ ->
         begin
           match sort t with
           | (T, t) -> read r.recall (term_vwit t po)
           | (V, t) -> read r.recall (valu_vwit t po)
           | _      -> r.default t
         end
      | VPtr _ ->
         begin
           match sort t with
           | (V, t) -> read r.recall (valu_vwit t po)
           | _      -> .
         end
      | TPtr _ ->
         begin
           match sort t with
           | (T, t) -> read r.recall (term_vwit t po)
           | _      -> .
         end
      | Valu(v) ->
         begin
           match (Norm.whnf v).elt with
           | UWit _ | EWit _ | VPtr _ -> read r.recall (term_vwit t po)
           | _ -> r.default t
         end
      | _      -> r.default t
    in
    log_gph "get_orig search %a" Ptr.print p;
    let t0 = unbox (map ~mapper:{mapper} (none (TPtr p))) in
    log_gph "get_orig %a ==> %a" Ptr.print p Print.ex t0;
    (!age, t0)

let is_let_underscore e = match e.elt with
  | Appl({elt = Valu({elt = LAbs(_,b,NoLz)})},_,NoLz)
        -> binder_constant (snd b)
  | _   -> false

(** What must be total for [t] to be total: for "C[u]", i.e. "(fun x { C[x] }) u",
    this is only [u], same for records and several arguments. *)
let rec total_args : term -> term list = fun t ->
  let rec fn us t = match t.elt with
    | Appl({elt = Valu {elt = LAbs(_,b,_)}},u,_) -> fn (u::us) (bndr_term b)
    | Valu {elt = Cons _ | Reco _}               -> us
    | _                                          -> []
  in
  let not_value u = match u.elt with Valu _ -> false | _ -> true in
  match List.filter not_value (fn [] t) with
  | [] -> [t]
  | us -> List.concat_map total_args us

(** Classes needed to evaluate the given pointers, with their rank: the nearest
    first. *)
let demanded : pool -> Ptr.t list -> (int, int) Hashtbl.t = fun po ps ->
  let adr p = ptr_adr (find p po) in
  let nodes = Hashtbl.create 67 in
  let add (tp,tn) =
    if not (get_ns tp po) then Hashtbl.add nodes (adr (Ptr.T_ptr tp)) tn in
  List.iter add (List.rev po.ts);
  let ranks = Hashtbl.create 67 in
  let todo = Queue.create () in
  List.iter (fun p -> Queue.add p todo) ps;
  while not (Queue.is_empty todo) do
    let a = adr (Queue.pop todo) in
    if not (Hashtbl.mem ranks a) then
      begin
        Hashtbl.add ranks a (Hashtbl.length ranks);
        let next = function
          | TN_Appl(t,u,_) -> Queue.add u todo; Queue.add t todo
          | TN_Case(v,_)   -> Queue.add (Ptr.V_ptr v) todo
          | TN_Proj(v,_)   -> Queue.add (Ptr.V_ptr v) todo
          | _              -> ()
        in
        List.iter next (Hashtbl.find_all nodes a)
      end
  done;
  ranks

(** Test if a value is the result of a computation that needs a case on another
    value. *)
let is_blocked_result : pool -> Ptr.v_ptr -> bool = fun po v ->
  let ranks = demanded po [Ptr.V_ptr v] in
  let other = function
    | (tp, TN_Case(w,_)) when not (get_ns tp po)  ->
       let w = Ptr.V_ptr w in
       not (eq_ptr po w (Ptr.V_ptr v)) && Hashtbl.mem ranks (ptr_adr (find w po))
    | _                                           -> false
  in
  List.exists other po.ts

(** get all terms blocking evaluation in the pool. The [goals] are the terms
    whose evaluation is useful. *)
let get_blocked : pool -> Ptr.t list -> blocked list = fun po goals ->
  let needed = demanded po goals in
  let priority age u =
    try max_int - Hashtbl.find needed (ptr_adr (find u po)) with Not_found -> age
  in
  log_aut "get blocked context:\n%a\n\n" (print_pool "        ") po;
  (*Format.eprintf "coucou 0 %d\n%!" (List.length !adone);*)
  let bl =
    List.fold_left (fun (acc:blocked list) (tp,tn) ->
      let u = Ptr.T_ptr tp in
      (*log_aut "testing %a %a %b %b\n%!" TPtr.print tp print_t_node tn
                     (get_ns tp po) (get_fs tp po);*)
      if not (get_ns tp po) && is_free u po then
      begin
        try
          match tn with
          | TN_Appl(_,v,l) when not (test_value v po) ->
             begin
               try
                 (*log_aut "testing Appl no value";*)
                 let (age, e) = get_orig v po in
                 (* no need to prove totality of let _ = t; u *)
                 if is_let_underscore e then raise Not_found;
                 let add acc e =
                   let b = BTot(priority age u, u,e) in
                   if List.exists (eq_blocked b) acc then acc
                   else
                     begin
                       log_aut "blocked arg %a" Print.ex e;
                       b :: acc
                     end
                 in
                 List.fold_left add acc (total_args e)
               with Not_found -> acc
             end
          | TN_Case(v,b) ->
             let cases = List.map fst (A.bindings b) in
             let (cases, enum) = match get_cases v po with
               | Some(l,b) -> (List.filter (fun x -> List.mem x l) cases, b)
               | None      -> (cases, false)
             in
             let (age, e) = get_orig (Ptr.V_ptr v) po in
             let kind = if enum then Enum else
                          if is_blocked_result po v then Result else Other in
             let b = BCas (priority age u, u, e, cases, kind) in
             if List.exists (eq_blocked b) acc then acc
             else
               begin
                 log_aut "blocked case %a %t" Print.ex e
                     (fun ch -> List.iter (Format.fprintf ch "%s ") cases);
                 b :: acc
               end
          | _ -> acc
        with Not_found -> acc
      end else acc
    ) [] po.ts
  in
  let bl =
    List.fold_left (fun acc (vp, vn) ->
        let u = Ptr.V_ptr vp in
        if is_nobox u po then acc else
          match vn with
          | VN_VWit(e) ->
             let (_,a,_) = !(e.valu) in
             let rec fn acc a =
               match  a.elt with
               | Memb(t,a) ->
                  let b = BTot(0, u,t) in (* TODO*)
                  let acc =
                    if List.exists (eq_blocked b) acc then acc else
                      begin
                        log_aut "blocked arg vwit %a" Print.ex t;
                        b :: acc
                      end
                  in
                  fn acc a
               | _ -> acc
             in
             fn acc a
          | _ -> acc
      ) bl po.vs
  in
  bl

(** the evaluations blocked in the pool, first those useful for the goal *)
let blocked_for : pool -> rel -> blocked list = fun pool rel ->
  let goals = match rel with
    | Equiv(t,_,u) -> [fst (add_term true true pool t);
                       fst (add_term true true pool u)]
    | NoBox _      -> []
  in
  get_blocked pool goals

(** Raised when a relation is not proved, with the blocked evaluations. *)
exception Failed_to_prove of rel * blocked list

(** Copy a relation with the values of its unification variables: they are lost when
    the time is rolled back. *)
let instantiate : rel -> rel = fun rel ->
  let mapper : type a. Mapper.recall -> a ex loc -> a ebox =
    fun {default; _} e -> default e in
  let copy t = unbox (Mapper.map ~mapper:{mapper} t) in
  match rel with
  | Equiv(t,b,u) -> Equiv(copy t, b, copy u)
  | NoBox v      -> NoBox (copy v)

(** The blocked evaluations are searched only if [blocked] is true. *)
let prove : pool -> bool -> rel -> unit = fun po blocked rel ->
  let st = save_time po in
  match deny po rel with
  | None    -> ()
  | Some po ->
     let bls = if blocked then blocked_for po rel else [] in
     UTimed.Time.rollback st;
     raise (Failed_to_prove(instantiate rel, bls))

(** {6 The search problem} *)

(** What is learned when typing, the oldest first. *)
type facts = Print.pretty list

(** A branch of a case or the unique one of a totality. *)
type branch =
  { name     : string (** constructor, empty for a totality *)
  ; facts    : facts  (** what is learned *)
  ; complete : bool   (** false if the last fact gave a contradiction, the next
                          ones are unknown *) }

(** A branch chosen by the search. *)
type decision =
  { id     : int  (** number of decisions before this one *)
  ; goal   : bool (** blocks the evaluation of the goal *)
  ; deps   : decision list (** those that introduce the witnesses it uses *)
  ; branch : branch }

(** The proof that is found. *)
type proof =
  | Done
  | Step of blocked * (branch * proof) list

type problem =
  { names   : Bindlib.ctxt
  ; root    : facts                     (** known at the beginning *)
  ; deny    : (pool -> pool) option     (** assume that the goal is false. It is
                                            [None] if the goal must be typed *)
  ; state   : pool -> blocked list option
                                        (** what blocks the goal or [None] if it
                                            is proved *)
  ; proved  : pool -> bool
  ; typed   : pool -> blocked -> branch list option
                                        (** [None] if it can not be typed *)
  ; c_max   : int                       (** maximum number of nested cases *)
  ; t_max   : int                       (** maximum depth of totalities *)
  ; c_worst : int ref
  ; t_worst : int ref
  ; c_short : bool ref                  (** set if more cases could be used *)
  ; t_short : bool ref                  (** the same for totalities *) }

(** {6 Facts} *)

(** [since old ps] gives the facts added to [old] in [ps]. *)
let since : Print.pretty list -> Print.pretty list -> facts = fun old ps ->
  let rec fn acc = function
    | l when l == old -> acc
    | []              -> acc
    | p :: l          -> fn (p::acc) l
  in
  fn [] ps

(** Test that all pointers in a fact belong to the given list. The other ones have
    no meaning in the pool where the fact is replayed by the search: see
    [replay]. *)
let replayable : valu list -> Print.pretty -> bool = fun ps p ->
  let open Iter in
  let iterator : type a. recall -> a ex loc -> unit = fun {default; _} e ->
    match Ast.sort e with
    | (V,{elt = VPtr p}) ->
       let same = function {elt = VPtr q} -> p == q | _ -> false in
       if not (List.exists same ps) then raise Exit
    | (T,{elt = TPtr _}) -> raise Exit
    | _                  -> default e
  in
  let iterator =
    { iterator; doclosed = true; dofixpnt = true; doepsiln = false }
  in
  let test : type a. a ex loc -> unit = fun e -> iter iterator e in
  try
    begin
      match p with
      | Print.Rela(Equiv(t,_,u)) -> test t; test u
      | Print.Rela(NoBox v)      -> test v
      | Print.CPrj(v,_,_)        -> test v
      | _                        -> ()
    end; true
  with Exit -> false

(** Test if some facts introduce a witness used in the given term. *)
let defines : facts -> term -> bool = fun facts e ->
  let is_def v = function
    | Print.Rela(NoBox w) -> eq_expr v w
    | _                   -> false
  in
  let open Iter in
  let iterator : type a. recall -> a ex loc -> unit = fun {default; _} e ->
    match e.elt with
    | VWit _ -> begin
        match Ast.sort e with
        | (V,v) -> if List.exists (is_def v) facts then raise Exit
      end
    | _      -> default e
  in
  let iterator =
    { iterator; doclosed = true; dofixpnt = true; doepsiln = false }
  in
  try iter iterator e; false with Exit -> true

(** Replace some witnesses or pointers. *)
let rename : (valu * vbox) list -> term -> tbox = fun ws t ->
  let open Mapper in
  let mapper : type a. recall -> a ex loc -> a ebox = fun {default; _} e ->
    match e.elt with
    | VWit _ | VPtr _ ->
       begin
         match Ast.sort e with
         | (V,v) -> (match List.find (fun (w,_) -> eq_expr v w) ws with
                     | (_,b)               -> b
                     | exception Not_found -> default e)
         | _     -> default e
       end
    | _                -> default e
  in
  if ws = [] then box t else map ~mapper:{mapper} t

(** Learn facts in a pool that may not be the one where they were learned. The
    projections may be pointers: they are computed again. *)
let replay : Bindlib.ctxt -> pool -> facts -> pool = fun names po facts ->
  (* [ps] associates the new pointers to the old ones *)
  let fn (ps, po) p =
    let ws = List.map (fun (w,w') -> (w, box w')) ps in
    let ren_t t = unbox (rename ws t) in
    let ren_v v = match (ren_t (none (Valu v))).elt with
      | Valu v -> v
      | _      -> assert false
    in
    let p = match p with
      | Print.Rela(Equiv(t,b,u)) -> Print.Rela(Equiv(ren_t t, b, ren_t u))
      | Print.Rela(NoBox v)      -> Print.Rela(NoBox (ren_v v))
      | Print.CPrj(v,l,w)        -> Print.CPrj(ren_v v, l, w)
      | p                        -> p
    in
    if not (replayable (List.map snd ps) p) then (ps, po) else
      match p with
      | Print.Rela r      -> (ps, snd (learn po r))
      | Print.CPrj(v,l,w) -> let (w',po,_) = find_proj po names v l in
                             ((w,w')::ps, po)
      | _                 -> (ps, po)
  in
  snd (List.fold_left fn ([], po) facts)

(** {6 Proofs} *)

let term = function BTot(_,_,e) | BCas(_,_,e,_,_) -> e

(** Term for a case or a totality on [e]. The end of each branch is given by
    [goal], from the name of the constructor, the variable equal to [e], if any,
    and the argument of the constructor. *)
let step_term : blocked -> tbox -> (string -> vbox option -> vbox option -> tbox)
                -> tbox = fun b e goal ->
  let var x = Some (vari no_pos x) in
  let lam x f = valu no_pos (labs no_pos NoLz None (none x) f) in
  let to_valu e = match e.elt with Valu v -> v | _ -> assert false in
  match b with
  | BTot _            ->
     appl no_pos NoLz (lam "t" (fun x -> goal "" (var x) None)) e
  | BCas(_,_,e0,cs,_) ->
     let case v x =
       let add c =
         let name = none (String.lowercase_ascii c) in
         A.add c (no_pos, name, fun y -> goal c x (var y))
       in
       case no_pos v (List.fold_right add (List.sort compare cs) A.empty)
     in
     match e0.elt with
     | Valu _ -> case (box_apply to_valu e) None
     | _      -> appl no_pos NoLz (lam "x" (fun x -> case (vari no_pos x) (var x))) e

(** The proof as a term, that ends with [t] in each branch. The witnesses used by
    the search are replaced by the variables that introduce them. *)
let to_term : term -> proof -> term = fun t p ->
  let bind facts x y =
    let gn t u = match t.elt, u.elt, x, y with
      | Valu {elt = Cons(_,w)}, _     , _     , Some y -> Some (w,y)
      | Valu w                , Valu _, _     , _      -> None
      | Valu w                , _     , Some x, _      -> Some (w,x)
      | _                                              -> None
    in
    let fn = function
      | Print.Rela(Equiv(t,true,u)) -> (match gn t u with None -> gn u t | r -> r)
      | _                           -> None
    in
    List.filter_map fn facts
  in
  let rec fn ws = function
    | Done        -> box t
    | Step(b,bps) ->
       step_term b (rename ws (term b)) (fun c x y ->
           let (br, p) = List.find (fun (br,_) -> br.name = c) bps in
           fn (bind br.facts x y @ ws) p)
  in
  unbox (fn [] p)

(** Remove from a term what the user can not write: the witnesses with a
    generated name, when they are equal to a known term. *)
let readable : term -> term = fun t ->
  let open Mapper in
  let def w = match !(w.valu) with
    | (_, {elt = Memb(u,_)}, _) when w.name.[0] = '$' -> Some u
    | _                                               -> None
  in
  let mapper : type a. recall -> a ex loc -> a ebox = fun {default; recall} e ->
    match e.elt with
    | Valu {elt = VWit w} when def w <> None -> recall (Stdlib.Option.get (def w))
    (* the text is the name of a variable, as we need a value *)
    | VWit w              when def w <> None ->
       let u = unbox (recall (Stdlib.Option.get (def w))) in
       vari no_pos (new_var (mk_free V) (Format.asprintf "%a" Print.atom u))
    | _                                      -> default e
  in
  unbox (map ~mapper:{mapper} t)

let is_qed : term -> bool = fun t ->
  match (Norm.whnf t).elt with
  | Valu {elt = Reco m} -> A.is_empty m
  | _                   -> false

(** Print a proof of [goal]. It can replace the text of the goal, that is given
    and ends the branches. If the goal is a step of "show", without text for its
    proof, this is a justification. *)
let print_proof : Bindlib.ctxt -> term -> string option -> Format.formatter
                  -> (term -> term) -> unit = fun names goal text ch p ->
  let (before, leaf, after) = match text with
    | Some ("qed" | "{}") | None when is_qed goal -> ("", "qed", "")
    | Some _              when is_qed goal   -> ("by (", "qed", ")")
    | Some s                                 -> ("(", s, ")")
    | None -> ("(", Format.asprintf "%a" Print.ex (readable goal), ")")
  in
  (* the text is the name of a variable *)
  let leaf = none (Valu(none (Vari(V, new_var (mk_free V) leaf)))) in
  Format.fprintf ch "%s%a%s" before (Print.ex_in names)
    (readable (p leaf)) after

(** {6 Decisions} *)

let by_id = List.sort (fun d1 d2 -> compare d1.id d2.id)
let mem d = List.exists (fun d' -> d'.id = d.id)
let without d = List.filter (fun d' -> d'.id <> d.id)
let union ds1 ds2 = List.filter (fun d -> not (mem d ds2)) ds1 @ ds2

let age  = function BTot(a,_,_) | BCas(a,_,_,_,_) -> a

let is_case = function BCas _ -> true | BTot _ -> false
let is_enum = function BCas(_,_,_,_,Enum) -> true | _ -> false
let is_result = function BCas(_,_,_,_,Result) -> true | _ -> false

(** see [priority] in [get_blocked]. *)
let is_goal b = age b > max_int / 2

(** {6 Search} *)

let denied : problem -> pool -> pool = fun pb po ->
  match pb.deny with None -> po | Some f -> f po

(** Undo the unifications done by a function. *)
let attempt : pool -> (unit -> 'a) -> 'a = fun po f ->
  Timed.Time.rollback po.time;
  let st = UTimed.Time.save () in
  match f () with
  | r           -> UTimed.Time.rollback st; r
  | exception e -> UTimed.Time.rollback st; raise e

(** Test if a witness is not used in the pool and equal to nothing else. *)
let is_unknown : pool -> term -> bool = fun po t ->
  let is_wit v = match (Norm.whnf v).elt with VWit _ -> true | _ -> false in
  match (Norm.whnf t).elt with
  | Valu v when is_wit v ->
     attempt po (fun () ->
         let (p, po) = add_term true true po t in
         let same q = eq_ptr po q p in
         let vs = List.filter (fun (q,_) -> same (Ptr.V_ptr q)) po.vs in
         MapKey.is_empty (parents p po) && List.length vs = 1
         && not (List.exists (fun (q,_) -> same (Ptr.T_ptr q)) po.ts))
  | _                    -> false

(** Test if there is no hope to prove a relation: nothing is known about one side
    and no blocked evaluation is useful. *)
let is_hopeless : pool -> rel -> blocked list -> bool = fun po rel bls ->
  match rel with
  | Equiv(t,_,u) -> not (List.exists is_goal bls)
                    && (is_unknown po t || is_unknown po u)
  | NoBox _      -> false

(** Test if the goal is proved after learning some facts. *)
let proved_with : problem -> pool -> facts -> bool = fun pb po facts ->
  attempt po (fun () ->
      match replay pb.names po facts with
      | exception Contradiction -> true
      | po                      -> pb.proved po)

(** A new pool with the initial facts and some decisions. *)
let rebuild : problem -> decision list -> pool = fun pb ds ->
  let facts = List.map (fun d -> d.branch.facts) (by_id ds) in
  List.fold_left (replay pb.names) (empty_pool ()) (pb.root :: facts)

(** Remove from [path] the cases that are not needed to prove the goal. The goal
    is proved again in a new pool. *)
let used : problem -> pool -> decision list -> decision list =
  fun pb po path ->
    let test ds = attempt po (fun () ->
      match denied pb (rebuild pb ds) with
      | exception Contradiction -> true
      | po                      -> pb.proved po)
    in
    let rec close acc d =
      if mem d acc then acc else List.fold_left close (d::acc) d.deps in
    (* a minimal part of [ds] to add to [kept], by dichotomy. The second half is
       reduced first: we prefer to remove the last decisions. *)
    let rec minimal kept ds =
      match List.filter (fun d -> not (mem d kept)) ds with
      | []  -> kept
      | _ when test kept -> kept
      | [d] -> close kept d
      | ds  ->
         let half = List.length ds / 2 in
         let ds1 = List.filteri (fun i _ -> i < half) ds in
         let ds2 = List.filteri (fun i _ -> i >= half) ds in
         let kept' = minimal (List.fold_left close kept ds1) ds2 in
         let ds2 = List.filter (fun d -> mem d kept') ds2 in
         let kept = List.fold_left close kept ds2 in
         minimal kept ds1
    in
    (* nothing to gain without a case that may be useless *)
    if List.for_all (fun d -> d.goal || d.branch.name = "") path then path
    else
      (* the last case is often enough, with those it depends on *)
      match List.find (fun d -> d.branch.name <> "") path with
      | d when test (close [] d) -> close [] d
      | _ | exception Not_found  -> minimal [] (by_id path)

(** Add to [ds] the decisions in [path] that are needed to type a step. *)
let needed : problem -> pool -> decision list -> blocked -> decision list
             -> decision list =
  fun pb po path b ds ->
    let def d = defines d.branch.facts (term b) in
    let ds = union (List.filter def path) ds in
    let typed () = match rebuild pb ds with
      | exception Contradiction -> true
      | po                      -> pb.typed po b <> None
    in
    if List.length ds = List.length path || attempt po typed then ds else path

(** Type a step in the pool [po] reached by the decisions in [path]. The result
    is kept in [adone] for the paths that extend this one. *)
let branches : problem -> (blocked * decision list * branch list) list ref
               -> pool -> decision list -> blocked -> branch list option =
  fun pb adone po path b ->
    let rec extends p path =
      p == path || match path with [] -> false | _ :: path -> extends p path in
    let same (b',p,_) = eq_blocked b b' && extends p path in
    let usable br = br.complete || proved_with pb po br.facts in
    match List.find same !adone with
    | (_, _, bs) when List.for_all usable bs -> Some bs
    | _ | exception Not_found                ->
       let res =
         (* if the goal is denied, typing a totality could stop on a
            contradiction and not infer all types *)
         if is_case b || pb.deny = None then pb.typed po b else
           match rebuild pb path with
           | exception Contradiction -> None
           | po                      -> pb.typed po b
       in
       match res with
       | None    -> None
       | Some bs -> adone := (b, path, bs) :: !adone; res

(** State of the search. *)
type state =
  { po   : pool
  ; path : decision list         (** the last one first *)
  ; todo : (int * blocked) list  (** with the level for a totality and the length
                                     of the path when it was found for a case *)
  ; old  : blocked list          (** all what was already in [todo] *)
  ; c    : int                   (** number of cases left *)
  ; t    : int                   (** level of the next totalities *) }

(** Add what blocks the goal to what remains to do, sorted by priority. *)
let add_blocked : state -> blocked list -> state = fun st bls ->
  let refresh (l,b) =
    (l, try List.find (eq_blocked b) bls with Not_found -> b) in
  let is_new b = not (List.exists (eq_blocked b) st.old) in
  let mark b = ((if is_case b then List.length st.path else st.t-1), b) in
  let bls = List.filter is_new bls in
  let cmp (l1,b1) (l2,b2) =
    if not (is_case b1 || is_case b2) && l1 <> l2 then compare l2 l1
    else compare (age b2) (age b1)
  in
  let todo = List.map refresh st.todo @ List.map mark bls in
  { st with todo = List.stable_sort cmp todo; old = bls @ st.old }

(** Raised when no proof is found. *)
exception No_proof

(** If [results] is given, a case on the result of a computation is done after the
    cases that this computation needs, and [results] is set if there is one. *)
let search_with : bool ref option -> problem -> pool -> blocked list -> proof =
  fun results pb po bls ->
  let adone = ref [] in
  let branches st b = branches pb adone st.po st.path b in
  (* the case with the smallest number of open branches *)
  let best st bs =
    let nb_open b =
      let is_open br = not (proved_with pb st.po br.facts) in
      match branches st b with
      | None    -> None
      | Some bs -> let n = List.length (List.filter is_open bs) in
                   log_aut "%d open branches: %a" n Print.ex (term b); Some n
    in
    let rec fn acc = function
      | []      -> acc
      | b :: bs ->
         match nb_open b, acc with
         | None  , _                      -> fn acc bs
         | Some n, _ when n <= 1          -> Some (n,b)
         | Some n, Some (m,_) when m <= n -> fn acc bs
         | Some n, _                      -> fn (Some (n,b)) bs
    in
    fn None bs
  in
  let rec first_totality st = function
    | []                                      -> None
    | (t,b) :: _ when not (is_case b) && t >= 0 && branches st b <> None
                                              -> Some (min t st.t, b)
    | _ :: bs                                 -> first_totality st bs
  in
  (* for recursive types, not to unfold the same one forever *)
  let rec oldest st = function
    | [] -> None
    | bs ->
       let depth = List.fold_left (fun n (m,_) -> min n m) max_int bs in
       let (bs, others) = List.partition (fun (m,_) -> m = depth) bs in
       match best st (List.map snd bs) with
       | None -> oldest st others
       | res  -> res
  in
  (* prove the goal, return the proof and the decisions that are used *)
  let rec solve st =
    match attempt st.po (fun () -> pb.state st.po) with
    | None     -> (used pb st.po st.path, Done)
    | Some bls -> choose (add_blocked st bls)
  and choose st =
    let cases = List.filter (fun (_,b) -> is_case b) st.todo in
    let (enums, others) = List.partition (fun (_,b) -> is_enum b) cases in
    let do_case cost b = step { st with c = st.c - cost; t = pb.t_max } b in
    match best st (List.map snd enums) with
    | Some(n,b) when n <= 1               -> do_case 0 b
    | Some(_,b) when st.c > 0 && is_goal b -> do_case 1 b
    | enum                                ->
    match first_totality st st.todo, enum with
    | Some(t,b), _                 -> step { st with t } b
    | None, Some(_,b) when st.c > 0 -> do_case 1 b
    | _                            ->
    let is_last (_,b) = match results with
      | Some r when is_result b -> r := true; true
      | _                       -> false
    in
    let (last, others) = List.partition is_last others in
    let find bs = if st.c > 0 then oldest st bs else None in
    match (match find others with None -> find last | res -> res) with
    | Some(_,b) -> do_case 1 b
    | None      ->
       if cases <> [] then pb.c_short := true;
       if List.length cases < List.length st.todo then pb.t_short := true;
       log_aut "FAIL"; raise No_proof
  and step st b =
    pb.c_worst := min st.c !(pb.c_worst);
    pb.t_worst := min st.t !(pb.t_worst);
    let st = { st with todo = List.filter (fun (_,b') -> b' != b) st.todo } in
    let deps = List.filter (fun d -> defines d.branch.facts (term b)) st.path in
    let rec fn ds acc = function
      | []            -> (needed pb st.po st.path b ds, Step(b,acc))
      | branch :: brs ->
         log_aut "(%d,%d) %a %s" st.c st.t Print.ex (term b) branch.name;
         let d = { id = List.length st.path; goal = is_goal b; deps; branch } in
         let path = d :: st.path in
         let (ds',p as res) = match replay pb.names st.po branch.facts with
           | exception Contradiction -> (used pb st.po path, Done)
           | po                      -> solve { st with po; path }
         in
         if mem d ds' then fn (union (without d ds') ds) ((branch,p)::acc) brs
         else (log_aut "useless: %a" Print.ex (term b); res)
    in
    match branches st b with
    | None    -> assert false (* already typed when it was chosen *)
    | Some bs -> fn [] [] bs
  in
  let st = { po; path = []; todo = []; old = []; c = pb.c_max; t = pb.t_max } in
  match denied pb po with
  | exception Contradiction -> Done
  | po                      -> snd (choose (add_blocked { st with po } bls))

(** Cases on results may give nothing, as they are given by other cases, or be
    all what is needed, if something is known about them. *)
let search : problem -> pool -> blocked list -> proof = fun pb po bls ->
  let c = !(pb.c_worst) and t = !(pb.t_worst) in
  let results = ref false in
  try search_with (Some results) pb po bls
  with No_proof when !results ->
    pb.c_worst := c; pb.t_worst := t;
    search_with None pb po bls

(** Limit for [c + t] when the levels are searched. *)
let max_levels = 10

(** Raised when there is no proof. The boolean tells if other levels could give one
    and the levels are those that were used. *)
exception No_level of bool * (int * int)

(** Search with the levels in the given list. Return the levels that are needed
    with the proof. *)
let search_levels : (int -> int -> problem) -> pool -> blocked list
                    -> (int * int) list -> (int * int) * proof =
  fun problem po bls ls ->
  (* increasing a level that was not too small gives the same search *)
  let same (c,t) (c',t',c_short,t_short) =
    (c = c' || c > c' && not c_short) && (t = t' || t > t' && not t_short) in
  let rec fn used failed = function
    | []                                       ->
       let more = List.exists (fun (_,_,c,t) -> c || t) failed in
       raise (No_level(more, used))
    | l :: ls when List.exists (same l) failed -> fn used failed ls
    | (c,t) :: ls                              ->
       log_aut "levels %d %d" c t;
       let pb = problem c t in
       let used () = (c - !(pb.c_worst), t - !(pb.t_worst)) in
       match attempt po (fun () -> search pb po bls) with
       | p                  -> (used (), p)
       | exception No_proof ->
          fn (used ()) ((c, t, !(pb.c_short), !(pb.t_short)) :: failed) ls
  in
  fn (0,0) [] ls

(** The levels to try, if one is unknown, by increasing sum. For the same sum, we
    start with a depth of one for totalities. *)
let all_levels : int option -> int option -> (int * int) list = fun c t ->
  let range = function
    | Some n -> [n]
    | None   -> List.init (max_levels + 1) (fun n -> n)
  in
  let ls = List.concat_map (fun c -> List.map (fun t -> (c,t)) (range t)) (range c) in
  let ls = match c, t with
    | None, None -> List.filter (fun (c,t) -> c + t <= max_levels) ls
    | _          -> ls
  in
  let key (c,t) = (c + t, abs (t - 1), t) in
  List.sort (fun l1 l2 -> compare (key l1) (key l2)) ls
