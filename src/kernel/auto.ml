(** Search of a proof for the automatic prover, using the basic ideas of the
    algorithm of Davis and Putnam. The search is done in the pool. What depends
    upon typing is given by the type [problem]. The proof is typed afterward:
    see [auto_prove] in [Typing]. *)

open Extra
open Bindlib
open Sorts
open Pos
open Ast
open Compare
open Equiv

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
  ; t_worst : int ref }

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
     appl no_pos NoLz (lam "$t" (fun x -> goal "" (var x) None)) e
  | BCas(_,_,e0,cs,_) ->
     let case v x =
       let add c =
         let name = none ("$" ^ String.lowercase_ascii c) in
         A.add c (no_pos, name, fun y -> goal c x (var y))
       in
       case no_pos v (List.fold_right add (List.sort compare cs) A.empty)
     in
     match e0.elt with
     | Valu _ -> case (box_apply to_valu e) None
     | _      -> appl no_pos NoLz (lam "$x" (fun x -> case (vari no_pos x) (var x))) e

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

(** {6 Decisions} *)

let by_id = List.sort (fun d1 d2 -> compare d1.id d2.id)
let mem d = List.exists (fun d' -> d'.id = d.id)
let without d = List.filter (fun d' -> d'.id <> d.id)
let union ds1 ds2 = List.filter (fun d -> not (mem d ds2)) ds1 @ ds2

let age  = function BTot(a,_,_) | BCas(a,_,_,_,_) -> a

let is_case = function BCas _ -> true | BTot _ -> false
let is_enum = function BCas(_,_,_,_,b) -> b | BTot _ -> false

(** see [priority] in [Equiv.get_blocked]. *)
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
    let rec minimal kept = function
      | []      -> kept
      | d :: ds -> minimal (if test (kept @ ds) then kept else d::kept) ds
    in
    (* nothing to gain without a case that may be useless *)
    if List.for_all (fun d -> d.goal || d.branch.name = "") path then path
    else minimal [] path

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

let search : problem -> pool -> blocked list -> proof = fun pb po bls ->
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
    match if st.c > 0 then oldest st others else None with
    | Some(_,b) -> do_case 1 b
    | None      -> log_aut "FAIL"; raise No_proof
  and step st b =
    pb.c_worst := min st.c !(pb.c_worst);
    pb.t_worst := min st.t !(pb.t_worst);
    let st = { st with todo = List.filter (fun (_,b') -> b' != b) st.todo } in
    let rec fn ds acc = function
      | []            -> (needed pb st.po st.path b ds, Step(b,acc))
      | branch :: brs ->
         log_aut "(%d,%d) %a %s" st.c st.t Print.ex (term b) branch.name;
         let d = { id = List.length st.path; goal = is_goal b; branch } in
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
