(** Subtyping for the flow graph only: nothing is proved, terms and sizes are
    ignored.

    The subtyping of [Typing] already adds the edges of the inclusions that it proves.
    This module is for the inclusions that it does not prove, and that may be false:
    - in [check u for t], [t] is evaluated, but we only know that it is equal to [u],
      which has the right type. The type of [t] may not be included in this type;
    - the constraints on abstract types, for all the instances of these types (see
      [apply_csts]);
    - the values that flow to a variable: its node is not the one of a real type. *)

open Extra
open Bindlib
open Sorts
open Pos
open Ast
open Epsilon
open Output
open Compare

(** What is needed to create witnesses and unification variables. *)
type ctxt = { names : Bindlib.ctxt ; new_uvar : 'a. 'a sort -> 'a ex loc }

(* The abstract type in head position. *)
let rec head_wit : type a. a sort -> a ex loc -> Flow_data.var option = fun s a ->
  let a = Norm.whnf a in
  match a.elt with
  | (UWit(w) | EWit(w)) ->
     let (_,_,f) = !(w.valu) in
     if has_pos (fst f) then Some (Flow_data.Var(Flow.loc (fst f), s, a)) else None
  | HApp(r,f,_)         -> head_wit (F(r,s)) f
  | _                   -> None

(* Replace a witness by an instance of the same quantifier. *)
let instance_wit : Flow_data.var -> Flow_data.var -> prop -> prop =
  fun (Flow_data.Var(_,s,w)) (Flow_data.Var(_,r,u)) a ->
  let mapper : type b. Mapper.recall -> b ex loc -> b ebox = fun { default; _ } e ->
    match e.elt with
    | UWit _ | EWit _ ->
       begin
         let (se, e) = sort e in
         match (eq_sort se s, eq_sort se r) with
         | (Eq.Eq, Eq.Eq) when eq_expr e w -> box u
         | _                               -> default e
       end
    | _               -> default e
  in
  unbox (Mapper.map ~mapper:{mapper} a)

(* Delay [f] if there is a unification variable in head position. *)
let rec hook_head : type a. a ex loc -> (unit -> unit) -> bool = fun a f ->
  match (Norm.whnf a).elt with
  | UVar(_,u)   -> uvar_hook u f; true
  | HApp(_,a,_) -> hook_head a f
  | _           -> false

(** Add the edges for the inclusion of [a] in [b]. Fixpoints are unrolled until we
    find a pair already seen. [lost] is called when a part of the flow is lost. *)
let rec subtype : ctxt -> (unit -> unit) -> prop -> prop -> unit =
  fun ctx lost a b ->
  let seen = ref [] in
  let same (a,b) (a',b') =
    UTimed.pure_test (fun () -> eq_expr a a' && eq_expr b b') ()
  in
  (* constants, always the same to find again the same pairs *)
  let tag : type a. a sort -> (a, p) bndr -> prop = fun s f ->
    bndr_subst f (ITag(s,-1))
  in
  let unit = Pos.none (Valu(Pos.none (Reco A.empty))) in
  let cst : type a. bool -> a sort -> (a, p) bndr -> prop = fun univ s f ->
    if is_type_sort s then
      let wit = if univ then uwit else ewit in
      bndr_subst f (fst (wit ~vis:false ctx.names s unit f)).elt
    else tag s f
  in
  let inst : type a. a sort -> (a, p) bndr -> prop = fun s f ->
    if is_type_sort s then
      let u = ctx.new_uvar s in
      Flow_data.add_inst s f u; bndr_subst f u.elt
    else tag s f
  in
  let unroll a = match a.elt with
    | FixM(s,o,f,l) -> unroll_FixM s o f l
    | FixN(s,o,f,l) -> unroll_FixN s o f l
    | _             -> a
  in
  let rec fn a b =
    let a = Norm.whnf a in
    let b = Norm.whnf b in
    let var = match b.elt with Prod(_, Flow.Var _) -> true | _ -> false in
    (* equality adds the edges between the nodes of [a] and [b] *)
    if var || not (eq_expr ~strict:false a b) then
    match (a.elt, b.elt) with
    (* the values flow to a variable *)
    | (Func(_,_,_,_,f)|Prod(_,f)|DSum(_,f)), Prod(_, (Flow.Var _ as x)) ->
       Flow.sub f x
    | HDef(_,d)      , _              -> fn d.expr_def b
    | _              , HDef(_,d)      -> fn a d.expr_def
    | (Rest(a,_) | Memb(_,a) | Impl(_,a)), _ -> fn a b
    | _, (Rest(b,_) | Memb(_,b) | Impl(_,b)) -> fn a b
    | _              , Univ(s,f)      -> fn a (cst true s f)
    | Exis(s,f)      , _              -> fn (cst false s f) b
    | Univ(s,f)      , _              -> fn (inst s f) b
    | _              , Exis(s,f)      -> fn a (inst s f)
    | (FixM _|FixN _), _
    | _              , (FixM _|FixN _) ->
       if not (List.exists (same (a,b)) !seen) then
         begin
           if List.length !seen > 50 then lost () else
           begin
             seen := (a,b) :: !seen;
             fn (unroll a) (unroll b)
           end
         end
    | Func(_,a1,b1,_,f1), Func(_,a2,b2,_,f2) ->
       Flow.sub f1 f2; fn a2 a1; fn b1 b2
    | Prod(m1,f1)    , Prod(m2,f2)
    | DSum(m1,f1)    , DSum(m2,f2)    ->
       Flow.sub f1 f2;
       let gn l (_,a) = match A.find l m2 with
         | (_,b)               -> fn a b
         | exception Not_found -> ()
       in
       A.iter gn m1
    | Arra(_,a)      , Arra(_,b)      -> fn a b
    (* a value can not be in both types *)
    | (Func _|Prod _|DSum _), (Func _|Prod _|DSum _) -> ()
    | _                               ->
       let retry () = subtype ctx lost a b in
       if not (hook_head a retry || hook_head b retry) then
         match List.filter_map (head_wit P) [a; b] with
         | [] -> lost ()
         | ws -> let cs = List.map (fun w -> (w,a,b)) ws in
                 Flow_data.add_csts cs
  in
  fn a b

(** Add the edges for the constraints on abstract types, for all the instances of
    these types. This may add new constraints and new instances. It can not be in
    [Flow_data]: [Env] needs [Flow_data], and [Compare] needs [Env]. *)
let apply_csts : ctxt -> unit = fun ctx ->
  let open Flow_data in
  let classes = Hashtbl.create 101 in
  let rec repr l = match Hashtbl.find_opt classes l with
    | None   -> l
    | Some l -> repr l
  in
  let link (l,m) =
    let (l,m) = (repr l, repr m) in
    if l <> m then Hashtbl.replace classes l m
  in
  let lost () =
    if !Flow.check then
      wrn_msg "flow: part of the flow is unknown for an abstract type"
  in
  (* same types with the same nodes: equality must not add edges *)
  let same : type a. a ex loc -> a ex loc -> bool = fun a b ->
    let edges = !Flow.edges in
    UTimed.pure_test (fun () -> eq_expr a b && !Flow.edges == edges) ()
  in
  let same_inst (Var(l,s,u)) (Var(m,r,v)) =
    l = m && match eq_sort s r with
             | Eq.Eq  -> same u v
             | Eq.NEq -> false
  in
  let same_cst (w,a,b) (w',a',b') = same_inst w w' && same a a' && same b b' in
  (* a variable instantiated by itself *)
  let trivial (Var(l,s,u)) = match head_wit s u with
    | Some(Var(m,r,v)) -> l = m && same_inst (Var(l,s,u)) (Var(m,r,v))
    | None             -> false
  in
  let test ((Var(l,_,_) as w),a,b) (Var(m,_,_) as i) =
    if repr l = repr m then
      subtype ctx lost (instance_wit w i a) (instance_wit w i b)
  in
  (* the elements of [l] which are not in [old], without repetition *)
  let news same old l =
    let add l x =
      if List.exists (same x) l || List.exists (same x) old then l else x::l
    in
    List.fold_left add [] l
  in
  let nb = ref 0 in
  let rec fn old_cs old_is new_cs new_is =
    incr nb;
    let links = !Flow.links in
    List.iter link links;
    let new_cs = news same_cst old_cs new_cs in
    let new_is = news same_inst old_is new_is in
    let cs = new_cs @ old_cs and is = new_is @ old_is in
    csts := []; insts := [];
    List.iter (fun c -> List.iter (test c) is) new_cs;
    List.iter (fun c -> List.iter (test c) new_is) old_cs;
    if !nb > 100 then lost ()
    else if !Flow.links != links then fn [] [] (!csts @ cs) (!insts @ is)
    else if !csts <> [] || !insts <> [] then fn cs is !csts !insts
    else (csts := cs; insts := is)
  in
  insts := List.filter (fun i -> not (trivial i)) !insts;
  csts  := news same_cst [] !csts;
  insts := news same_inst [] !insts;
  let cs = all (fun d -> d.csts) in
  if cs <> [] then
    begin
      let (my_cs, my_is) = (!csts, !insts) in
      List.iter link (all (fun d -> d.links));
      let is = all (fun d -> d.insts) in
      fn [] [] cs is;
      csts  := my_cs @ news same_cst  cs !csts;
      insts := my_is @ news same_inst is !insts
    end
