(** Main type-checking and subtyping functions. *)

open Extra
open Bindlib
open Sorts
open Pos
open Ast
open Epsilon
open Equiv
open Output
open Uvars
open Compare
open Memo

exception Failed_to_prove = Auto.Failed_to_prove

type sorted = E : 'a sort * 'a ex loc -> sorted

exception Cannot_unify of prop * prop
let cannot_unify : prop -> prop -> 'a =
  fun a b -> raise (Cannot_unify(a,b))

exception Loops of term
let loops : term -> 'a =
  fun t -> raise (Loops(t))

exception Reachable

exception No_typing_IH of strloc

exception No_subtyping_IH of strloc * strloc

exception Illegal_effect of Effect.pml_effect

exception Bad_subtyping of prop

exception Bad_delim of term * string

exception Unexpected_error of string
let unexpected : string -> 'a =
  fun msg -> raise (Unexpected_error(msg))


(* exception you do not want to catch in the subtype and type_check function. *)
let chk_exc = function
  | Invalid_argument _
    | Out_of_memory
    | Failure _
    | Assert_failure _
    | Exit | Contradiction
    | Not_found as e ->
     Format.eprintf "THIS SHOULD NOT HAPPEND %s" (Printexc.to_string e);
     Printexc.print_backtrace stderr;
     exit 1
  | Bad_memo -> true
  | _ -> false


(* Exceptions to be used in case of failure. *)
exception Type_error of sorted * prop * exn
let type_error : ?auto:bool -> sorted -> prop -> exn -> 'a =
  fun ?(auto=false) t p e ->
    match e with
    | Type_error(E(_,t),_,_)
         when has_pos t.pos -> raise e
    | e  when auto || chk_exc e -> raise e
    | _                     -> raise (Type_error(t, p, e))

exception Subtype_msg of pos * string
let subtype_msg : pos -> string -> 'a =
  fun pos msg -> raise (Subtype_msg(pos, msg))

exception Effect_clash of pos

exception Subtype_error of term * prop * prop * exn
let subtype_error : term -> prop -> prop -> exn -> 'a =
  fun t a b e ->
    match e with
    | Subtype_error _   -> raise e
    | Failed_to_prove _ -> raise e
    | e when chk_exc e -> raise e
    | _                 -> raise (Subtype_error(t,a,b,e))

(* Type_error may contrain break to report good error when interrupted.*)
let rec is_break = function
  | Sys.Break -> true
  | Type_error(_,_,e) | Subtype_error(_,_,_,e) -> is_break e
  | _ -> false

(* The result of a function that starts with some [let]. *)
let rec result : term -> term option = fun f ->
  match f.elt with
  | Valu {elt = LAbs(_,b,NoLz); _} ->
     let t = bndr_term b in
     (match t.elt with
      | Appl(f,_,NoLz) -> (match result f with None -> Some t | r -> r)
      | _              -> Some t)
  | _                              -> None

(* Is the origin of the error a relation that only depends upon the unification variables
   created after the first [n], for a [qed] or for the result of the function [f]? *)
let rec goal_failed n f = function
  | Type_error(E(T,t),_,Failed_to_prove(Equiv(u,_,v),_)) ->
     let is_new e = List.for_all (fun (U(_,v)) -> v.uvar_key >= n) (uvars e) in
     let is_result () = match result f with
       | Some r -> Flow.loc t.pos = Flow.loc r.pos
       | None   -> false
     in
     is_new u && is_new v && (Auto.is_qed t || is_result ())
  | Type_error(_,_,e) | Subtype_error(_,_,_,e) -> goal_failed n f e
  | _ -> false

(* Is the origin of the error a relation without unification variables, that is not
   about the term [u]? *)
let rec other_relation_failed u = function
  | Failed_to_prove(Equiv(t,_,v),_)            ->
     uvars t = [] && uvars v = []
     && not (eq_expr ~strict:true t u || eq_expr ~strict:true v u)
  | Type_error(_,_,e) | Subtype_error(_,_,_,e) -> other_relation_failed u e
  | _                                          -> false

(* Log functions registration. *)
let log_sub = Log.register 's' (Some "sub") "subtyping informations"
let log_sub = Log.(log_sub.p)

let log_typ = Log.register 't' (Some "typ") "typing informations"
let log_typ = Log.(log_typ.p)

type auto_ctxt =
  { tlvl  : int option (* unknown if not given *)
  ; clvl  : int option
  ; doing : bool
  ; verbose : bool (* print the proofs *)
  ; auto  : bool
  ; blocked : bool (* search the blocked evaluations when [auto] is false *)
  ; last  : Print.pretty list ref (* all what was known when the last relation
                                     was learned or not proved *)
  ; closed : (string * Print.pretty list) list ref (* contradictory branches *)
  ; tused : int ref (* levels that were really needed *)
  ; cused : int ref
  }

(* constant for loop detection in sub typing *)
let sub_max = ref 10

type auto_lvl = { mutable t : int option
                ; mutable c : int option
                ; mutable v : bool }

let default_auto_lvl = { t = Some 1; c = Some 0; v = false }

let auto_empty () =
  { tlvl  = default_auto_lvl.t
  ; clvl  = default_auto_lvl.c
  ; doing = false
  ; verbose = default_auto_lvl.v
  ; auto  = true
  ; blocked = false
  ; last  = ref []
  ; closed = ref []
  ; tused = ref 0
  ; cused = ref 0
  }

type sub_adone =
  SA : 'a sort * ('a, 'a) bndr * 'b sort * ('b,'b) bndr -> sub_adone

(* Kind of subtyping induction hypotheses. For those being proved, we keep the
   sizes used in this proof. *)
type sub_ih =
  | Manual                    (* given by the user *)
  | Generic  of ordi array    (* being proved for a generic subject *)
  | Specific of ordi array    (* being proved for a specific subject only, can
                                 not be applied *)

(* What was introduced since the last [delim]. The rest may only be used if its type is pure:
   otherwise, a continuation of outside could be called. *)
type inside =
  { vars   : (vwit, string) eps list
  ; stacks : (swit, string) eps list
  ; fixs   : fix_schema list }

(* Context. *)
type ctxt  =
  { uvarcount : int ref
  ; equations : pool
  ; ctx_names : Bindlib.ctxt
  (* the first of the pair is positive, the second
     is stricly less than the first *)
  ; positives : (ordi * ordi) list
  ; fix_ihs   : ((t,v) bndr, fix_schema) Buckets.t
  ; sub_ihs   : (sub_schema * sub_ih) list
  ; sub_adone : (sub_adone * int) list
  (* terms denoting the current subject of subtyping, and what has been
     learned from the type on the left since we have this subject *)
  ; subject   : term list * rel list
  (* relations established by the current subtyping proof: what is learned from
     the type on the left and the conclusions of the induction hypotheses *)
  ; concls    : rel list ref
  (* what remains to be proved about the current subject: restrictions of the
     type on the right *)
  ; goals     : rel list
  ; top_ih    : Scp.index * ordi array
  ; add_calls : (unit -> unit) list ref
  ; auto      : auto_ctxt
  ; memo      : memo_tmp
  ; proofs    : proofs
  ; callgraph : Scp.t
  ; pretty    : Print.pretty list
  ; totality  : Effect.t
  ; delim     : inside option
  (* position of the macro that is being typed *)
  ; macro     : pos
  (* [None] for the real typing. It is only set by [flow_term], for the term [t] of
     [check u for t], after the real typing of [u]: [t] is visited to add its edges,
     nothing is proved and the result is not used. *)
  ; flow_only : flow_ctxt option }

and flow_ctxt =
  (* the recursive functions with the types used to visit their bodies *)
  { flow_fixs : ((t, v) bndr * prop) list ref
  (* recursive calls, treated when the types of their arguments are known *)
  ; flow_todo : (unit -> unit) list ref
  (* number of the first unification variable of this visit *)
  ; flow_first : int
  (* called when a part of the flow is lost *)
  ; flow_lost : unit -> unit }

let empty_ctxt ?(memo=(empty_memo_tbl (), [])) () =
  { uvarcount = ref 0
  ; equations = empty_pool ()
  ; ctx_names = Bindlib.empty_ctxt
  ; positives = []
  ; fix_ihs   = Buckets.empty (eq_bndr T)
  ; sub_ihs   = []
  ; sub_adone = []
  ; subject   = ([], [])
  ; concls    = ref []
  ; goals     = []
  ; top_ih    = (Scp.root, [| |])
  ; add_calls = ref []
  ; auto      = auto_empty ()
  ; callgraph = Scp.create ()
  ; pretty    = []
  ; memo      = (fst memo, [])
  ; proofs    = make_proofs (snd memo)
  (* No effect at toplevel, see [type_check] for the exception *)
  ; totality  = Effect.(known[])
  ; delim     = None
  ; macro     = no_pos
  ; flow_only = None }

let add_pretty ctx known p =
  if known then ctx else { ctx with pretty = p :: ctx.pretty }

let add_path x ctx =
  let (tbl, ps) = ctx.memo in
  let memo = (tbl, x::ps) in
  { ctx with memo }

let new_uvar : type a. ctxt -> a sort -> a ex loc = fun ctx s ->
  let c = ctx.uvarcount in
  let i = !c in incr c;
  log_uni "?%i : %a" i Print.sort s;
  Pos.none (UVar(s, { uvar_key = i
                    ; uvar_val = ref (Unset [])
                    ; uvar_pur = ref false}))

let opred ctx o =
  match (Norm.whnf o).elt with
  | Succ o' -> o'
  | _       -> new_uvar ctx O (* NOTE: Ordinal.less is always tested later *)

let add_positive : ctxt -> ordi -> ordi -> ctxt = fun ctx o oo ->
  let o = Norm.whnf o in
  match o.elt with
  | Conv    -> ctx
  | Succ(_) -> ctx
  | _       -> if List.exists (fun (o',_) -> eq_expr o o') ctx.positives then
                 ctx
               else
                 let ctx = add_pretty ctx false (Posi o) in
                 {ctx with positives = (o,oo) :: ctx.positives}

(* Instantation of heterogenous binder with uvars. *)
let rec instantiate : type a b. ctxt -> (a, b) bseq -> b =
  fun ctx seq ->
    match seq with
    | BLast(s,f) -> let u = new_uvar ctx s in
                    subst f u.elt
    | BMore(s,f) -> let u = new_uvar ctx s in
                    instantiate ctx (subst f u.elt)

let extract_vwit_type : valu -> prop = fun v ->
  match (Norm.whnf v).elt with
  | VWit{valu={contents = (_,a,_)}} -> a
  | VDef(v)                         -> v.value_type
  | _                  -> assert false (* should not happen *)

let extract_swit_type : stac -> prop = fun s ->
  match (Norm.whnf s).elt with
  | SWit{valu={contents=(_,a)}} -> a
  | _               -> assert false (* should not happen *)

type typ_rule =
  | Typ_VTyp   of sub_proof * typ_proof
  | Typ_TTyp   of sub_proof * typ_proof
  | Typ_TSuch  of typ_proof
  | Typ_VSuch  of typ_proof
  | Typ_VWit   of sub_proof
  | Typ_VDef   of value * sub_proof
  | Typ_DSum_i of sub_proof * typ_proof
  | Typ_DSum_e of typ_proof * typ_proof list
  | Typ_Func_i of sub_proof * typ_proof
  | Typ_Func_e of typ_proof * typ_proof
  | Typ_Func_s of typ_proof * typ_proof
  | Typ_Prod_i of sub_proof * typ_proof list
  | Typ_Prod_e of typ_proof
  | Typ_Name   of typ_proof * stk_proof
  | Typ_Mu     of typ_proof
  | Typ_Scis
  | Typ_FixY   of typ_proof
  | Typ_Ind    of fix_schema * sub_proof
  | Typ_Goal   of string
  | Typ_Prnt   of sub_proof
  | Typ_Repl   of typ_proof
  | Typ_Delm   of typ_proof
  | Typ_Cont
  | Typ_Clck   of sub_proof * typ_proof
  | Typ_Oper   of sub_proof * typ_proof list
  | Typ_Chck   of typ_proof * typ_proof
  | Typ_Auto   of typ_rule ref

and  stk_rule =
  | Stk_Push   of sub_rule * typ_proof * stk_proof
  | Stk_Fram   of typ_proof * stk_proof
  | Stk_SWit   of sub_rule
  | Stk_Goal   of string

and  sub_rule =
  | Sub_Equal
  | Sub_Func   of (sub_proof * sub_proof option) option
  | Sub_Prod   of sub_proof list
  | Sub_DSum   of sub_proof list
  | Sub_Univ_l of sub_proof
  | Sub_Exis_r of sub_proof
  | Sub_Univ_r of sub_proof
  | Sub_Exis_l of sub_proof
  | Sub_Rest_l of sub_proof option (* None means contradictory context. *)
  | Sub_Rest_r of sub_proof option
  | Sub_Impl_l of sub_proof option (* None means contradictory context. *)
  | Sub_Impl_r of sub_proof option
  | Sub_Memb_l of sub_proof option (* None means contradictory context. *)
  | Sub_Memb_r of sub_proof
  | Sub_Gene   of sub_proof
  | Sub_FixM_r of bool * sub_proof (* boolean true if infinite rule *)
  | Sub_FixN_l of bool * sub_proof (* boolean true if infinite rule *)
  | Sub_FixM_l of bool * sub_proof (* boolean true if infinite rule *)
  | Sub_FixN_r of bool * sub_proof (* boolean true if infinite rule *)
  | Sub_Ind    of sub_schema
  | Sub_Scis

and typ_proof = term * prop * typ_rule
and stk_proof = stac * prop * stk_rule
and sub_proof = term * prop * prop * sub_rule

type goal_cb +=
   | Auto of (ctxt -> typ_rule ref -> p ex loc -> unit)

let print_goal ctx str pos c =
  if !verbose > Silent then begin
      wrn_msg "goal (value) %S %a" str print_wrn_pos pos;
      Print.pretty ctx.pretty;
      Format.printf "|- %a\n%!" Print.ex c;
    end

(* Is the first position inside the second one ? *)
let inside : pos -> pos -> bool = fun p q ->
  has_pos p && Pacomb.Input.filename p.infos = Pacomb.Input.filename q.infos
  && q.offset_start <= p.offset_start && p.offset_end <= q.offset_end

(* Inside a macro, we keep the position of its use, except for its arguments. *)
let in_macro : ctxt -> pos -> ctxt = fun ctx p ->
  if has_pos p && (not (has_pos ctx.macro) || inside p ctx.macro) then
    { ctx with macro = p }
  else ctx

let learn_nobox : ctxt -> valu -> ctxt = fun ctx v ->
  ctx.auto.last := Print.Rela (NoBox v) :: ctx.pretty;
  if ctx.flow_only <> None then ctx else
  let (known, equations) = add_nobox v ctx.equations in
  let ctx = add_pretty ctx known (Print.Rela (NoBox v)) in
  { ctx with equations }

let learn : ctxt -> rel -> ctxt = fun ctx c ->
  ctx.auto.last := Print.Rela c :: ctx.pretty;
  if ctx.flow_only <> None then ctx else
  let (known, equations) = learn ctx.equations c in
  let ctx = add_pretty ctx known (Print.Rela c) in
  { ctx with equations }

let in_delim : (inside -> inside) -> ctxt -> ctxt = fun f ctx ->
  { ctx with delim = Option.map f ctx.delim }

let add_var : valu -> ctxt -> ctxt = fun wit -> match wit.elt with
  | VWit w -> in_delim (fun i -> { i with vars = w :: i.vars })
  | _      -> fun ctx -> ctx

let outside_delim t c =
  type_error (E(T,t)) c (Bad_delim (t, "This has an impure type, and comes from outside of the delim"))

(* [t] is a goal of auto, that was not reached because of a contradiction. *)
let auto_closed ctx name t =
  match t.elt with
  | Goal(_,_,Auto _) ->
     ctx.auto.closed := (name, !(ctx.auto.last)) :: !(ctx.auto.closed)
  | _                -> ()

let prove_rel ctx e =
  try Auto.prove ctx.equations (ctx.auto.auto || ctx.auto.blocked) e
  with Failed_to_prove _ as ex -> ctx.auto.last := ctx.pretty; raise ex

let set_subject : ctxt -> term -> ctxt = fun ctx t ->
  if is_in t (fst ctx.subject) then ctx
  else { ctx with subject = ([t], []) }

(* To use when something is assumed that does not follow from the type on the
   left: what is established after that can not be used outside. *)
let local_concls : ctxt -> ctxt = fun ctx -> { ctx with concls = ref [] }

(* Learn a relation as a property of the current subject. *)
let learn_fact : ctxt -> rel -> ctxt = fun ctx c ->
  let (ts, cs) = ctx.subject in
  ctx.concls := c :: !(ctx.concls);
  learn { ctx with subject = (ts, c :: cs) } c

(* Learn that the current subject is equal to a term. *)
let learn_subject : ctxt -> term -> term -> ctxt = fun ctx t u ->
  let (ts, cs) = ctx.subject in
  let is_wit = match (Norm.whnf u).elt with
    | Valu v -> Misc.is_wit (Norm.whnf v)
    | _      -> false
  in
  let c = Equiv(t,true,u) in
  if is_in u ts then learn ctx c
  else if is_wit then learn { ctx with subject = (u :: ts, cs) } c
  else learn_fact ctx c

let learn_value : ctxt -> term -> prop -> valu * ctxt = fun ctx t a ->
  let (v,ctx,nb) =
    match is_nobox_value t with
    | Some (v,nb) -> (v, ctx, nb)
    | None ->
       let ae =
         match (Norm.whnf a).elt with
         | Memb(u,_) when eq_expr t u -> a
         | _ -> Pos.none (Memb(t,a))
       in
       let (vwit, ctx_names) =
         vwit ~vis:false ctx.ctx_names idt_valu ae Ast.bottom
       in
       let ctx = { ctx with ctx_names } in
       let twit = Pos.none (Valu vwit) in
       let ctx = learn ctx (Equiv(t,true,twit)) in
       (vwit, ctx, false)
  in
  if nb then (v,ctx) else
    let ctx = learn_nobox ctx v in
    (v, ctx)

(* Safe version of Obj.repr *)
type any_bndr = Any : ('a,'b) bndr -> any_bndr [@@unboxed]

(* Add to the context some conditions.
   A condition c is added if c false implies wit in a is false.
   as wit may be assumed not box, if c false implies wit = Box,
   c can be added.

   It also raises a Contradiction if a value of the wring type
   is in the pool. *)
let learn_equivalences : ctxt -> valu -> prop -> ctxt = fun ctx wit a ->
  if ctx.flow_only <> None then ctx else
  let adone = ref [] in
  let rec fn ctx wit a =
    let twit = Pos.none (Valu wit) in
    match (Norm.whnf a).elt with
    | HDef(_,e)  -> fn ctx wit e.expr_def
    | Memb(t,a)  -> let ctx = learn ctx (Equiv(twit,true,t)) in
                    fn ctx wit a
    | Rest(a,c)  -> fn (learn ctx c) wit a
    | Exis(s, f) -> let (t, ctx_names) = ewit ~vis:false ctx.ctx_names s twit f in
                    let ctx = { ctx with ctx_names } in
                    fn ctx wit (bndr_subst f t.elt)
    | Func(_)    -> find_labs ctx.equations wit; ctx
    | Prod(fs,_) ->
       A.fold (fun lbl (_, b) ctx ->
           let (v,pool,ctx_names) =
             find_proj ctx.equations ctx.ctx_names wit lbl
           in
           let ctx = add_pretty ctx false (CPrj(wit,lbl,v)) in
           let ctx = { ctx with equations = pool; ctx_names } in
           fn ctx v b) fs ctx
    | DSum(fs,_) ->
       begin
         match find_sum ctx.equations wit with
         | None ->
            if A.length fs = 1 then
              A.fold (fun c (_,b) ctx ->
                  let cwit = vdot wit c in
                  let (vwit, ctx) = learn_value ctx cwit b in
                  fn ctx vwit b) fs ctx
            else ctx
         | Some(s,v,pool) ->
            try
              let (_, b) = A.find s fs in
              let ctx = { ctx with equations = pool } in
              fn ctx v b
            with Not_found -> raise Contradiction
       end
    (** Learn positivity of the ordinal *)
    | FixM(s,o,f,l)  ->
       if List.memq (Any f) !adone then ctx else
         begin
           adone := (Any f) :: !adone;
           let (bound, ctx) =
             match (Norm.whnf o).elt with
             | Succ(o) when Variance.monotone f -> (o, ctx)
             | _       ->
                (** We know that o is positive and wit in a
                    so we can build an eps < o *)
                let f o = unroll_FixM s (Pos.none o) f l in
                let f = raw_binder "o" true 0 (mk_free O) f in
                let (o', ctx_names) = owmu ctx.ctx_names o twit (no_pos, f) in
                (o', { ctx with ctx_names })
           in
           let ctx = add_positive ctx o bound in
           fn ctx wit (unroll_FixM s bound f l)
         end
    | _          -> ctx
  in fn ctx wit a

(* A term that has a value and uses no continuation gives a value to all its
   arguments: those that are calls get a name, with the type found in the proof. *)
let rec name_arguments : ctxt -> typ_proof -> ctxt = fun ctx (_,_,r) ->
  match r with
  | Typ_Func_s(f,((u,a,_) as p)) | Typ_Func_e(f,((u,a,_) as p)) ->
     let ctx = name_arguments (name_arguments ctx f) p in
     let rec is_call t = match (Norm.whnf t).elt with
       | Appl(t,_,_)  -> is_call t
       | Valu v       -> (match (Norm.whnf v).elt with LAbs _ -> false | _ -> true)
       | HDef _       -> true
       | _            -> false
     in
     begin match (Norm.whnf u).elt with
     | Appl(f,_,_) when is_call f ->
        let (v,ctx) = learn_value ctx u a in
        learn_equivalences ctx v a
     | _                          -> ctx
     end
  | _ -> ctx

let learn_equivalences_term : ctxt -> term -> prop -> ctxt = fun ctx t a ->
  match to_value t ctx.equations with
  | (Some(v), equations) ->
     let ctx = { ctx with equations } in
     learn_equivalences ctx v a
  | (_      , equations) ->
     { ctx with equations }

let rec is_singleton : prop -> term option = fun t ->
  match (Norm.whnf t).elt with
  | Memb(x,_) -> Some x
  | Rest(t,_) -> is_singleton t
  | _         -> None (* TODO #10: more cases are possible *)

(* add to the context some conditions.
   A condition c is added if c false implies wit in a is true.
   as wit may be assumed not box, if c false implies a = Top,
   c can be added

   The optional argument arg, is given when wit is a lambda.
   in this case, arg is a term such that (wit arg) not in c.
   Therefore, if c = Func(t in a,b) one must have arg = t, otherwise
   arg could not be a counter example.
*)
let learn_neg_equivalences
    : ctxt -> valu -> valu option -> prop -> prop * ctxt =
  fun ctx wit arg a ->
    let adone = ref [] in
    let twit = Pos.none (Valu wit) in
    let rec fn ctx a =
      let a = Norm.whnf a in
      match (Norm.whnf a).elt, arg with
      | HDef(_,e), _ -> fn ctx e.expr_def
      | Impl(c,a), _ -> fn (learn ctx c) a
      | Univ(s,f), _ -> let (t, ctx_names) = uwit ~vis:false ctx.ctx_names s twit f in
                        let ctx = { ctx with ctx_names } in
                        let u = bndr_subst f t.elt in
                        fn ctx u
      | Func(t,b,_,_,_), Some arg -> (a, learn_equivalences ctx arg b)
      (** Learn positivity of the ordinal *)
      | FixN(s,o,f,l), _ ->
       if List.memq (Any f) !adone then (a, ctx) else
         begin
           adone := (Any f) :: !adone;
           let (bound, ctx) =
             match (Norm.whnf o).elt with
             | Succ(o) when Variance.monotone f -> (o, ctx)
             | _       ->
                (** We know that o is positive and wit in a
                    so we can build an eps < o *)
                let f o = unroll_FixN s (Pos.none o) f l in
                let f = raw_binder "o" true 0 (mk_free O) f in
                let (o', ctx_names) = ownu ctx.ctx_names o twit (no_pos, f) in
                (o', { ctx with ctx_names })
           in
           let ctx = add_positive ctx o bound in
           fn ctx (unroll_FixN s bound f l)
         end
      | _          -> (a, ctx)
    in fn ctx a

let learn_neg_equivalences_term
    : ctxt -> term -> prop -> prop * ctxt =
  fun ctx t c ->
    (* term_is_value below cost too much if there is nothing to do *)
    let rec learn_has_job a =
      let a = Norm.whnf a in
      match a.elt with
      | HDef(_,e) -> learn_has_job e.expr_def
      | Impl(c,a) -> true
      | Univ(s,f) -> true
      | FixN(s,o,f,l) -> true
      | _ -> false
    in
    if learn_has_job c then
      match to_value t ctx.equations with
      | (None, equations)    -> (c, { ctx with equations })
      | (Some(v), equations) ->
         let ctx = { ctx with equations } in
         learn_neg_equivalences ctx v None c
    else (c, ctx)

let term_is_value : term -> ctxt -> bool * bool * ctxt = fun t ctx ->
  let (is_val, no_box, equations) = is_value t ctx.equations in
  (is_val, no_box, {ctx with equations})

let print_pos : Format.formatter -> (ordi * ordi) list -> unit =
  fun ch os ->
    match os with
    | [] -> output_string ch "∅"
    | os -> let print ch (o, oo) =
              Format.fprintf ch "%a (> %a)" Print.ex o Print.ex oo
            in print_list print ", " ch os

let is_conv : ordi -> bool = fun o ->
  match (Norm.whnf o).elt with
  | Conv -> true
  | _    -> false

(** Time for one automatic proof, in seconds, over which there is a warning. *)
let auto_time = ref 0.1

(** Run a function, and print a warning with its position if it is too slow. *)
let warn_slow : pos -> (unit -> 'a) -> 'a = fun pos fn ->
  let start = Sys.time () in
  let warn () =
    let time = Sys.time () -. start in
    if time > !auto_time then
      wrn_msg "%.1fs for an automatic proof %a" time Pos.print_wrn_pos pos
  in
  match fn () with
  | r           -> warn (); r
  | exception e -> warn (); raise e

let type_chrono = Chrono.create "typing"
let sub_chrono = Chrono.create "subtyping"
let auto_chrono = Chrono.create "auto"
let check_fix_chrono = Chrono.create "chkfix"
let check_sub_chrono = Chrono.create "chksub"

(* Raised when the induction hypothesis with the given index is needed whereas
   it is being proved for a specific subject. *)
exception Need_induction of Scp.index

(* Raised when the induction hypothesis with the given index would apply, but some
   of its conditions do not hold: those which are false in the list. *)
exception Bad_conditions of Scp.index * bool list

type check_sub =
  | Sub_Applies of sub_rule
  | Sub_New of ctxt * (prop * prop)
  | Sub_Schema of ctxt * sub_schema * ordi array

(* Inductive or coinductive type with a size which is not ∞. *)
let is_sized : prop -> bool = fun a ->
  match (Norm.whnf a).elt with
  | FixM(_,o,_,_) -> not (is_conv o)
  | FixN(_,o,_,_) -> not (is_conv o)
  | _             -> false

(* Put back the delayed goals in the type on the right. *)
let rest_goals : ctxt -> prop -> prop = fun ctx b ->
  List.fold_left (fun b e -> Pos.none (Rest(b,e))) b ctx.goals

(* Separate the restrictions at the root of a type, the innermost first. *)
let rec split_rest : prop -> rel list * prop = fun a ->
  match (Norm.whnf a).elt with
  | Rest(a,c) -> let (cs,a) = split_rest a in (cs @ [c],a)
  | _         -> ([],a)

(* Test if a relation can be proved without [auto]. *)
let is_provable : ctxt -> rel -> bool = fun ctx e ->
  let st = save_time ctx.equations in
  try prove_rel ctx e; true
  with Failed_to_prove _ -> UTimed.Time.rollback st; false

(* Prove the delayed goals, the innermost first, knowing [cs] and that [t] has
   type [a]. *)
let prove_goals : ctxt -> rel list -> term -> prop -> ctxt = fun ctx cs t a ->
  let rec fn ctx = function
    | []       -> ()
    | e::goals ->
       (* To instantiate the unification variables of [e], we may need the next
          goals (typically that they are values). They do not depend on [e]. *)
       let ctx_e =
         if rel_uvars e = [] then ctx
         else try List.fold_left learn ctx (List.rev goals)
              with Contradiction -> ctx
       in
       prove_rel ctx_e e;
       fn ctx goals
  in
  if ctx.goals <> [] then
    begin
      try fn (learn_equivalences_term (List.fold_left learn ctx cs) t a) ctx.goals
      with Contradiction -> ()
    end;
  { ctx with goals = [] }

(* "x ∈ ∃l, l ∈ b(l)" is equivalent to "x ∈ b(x)" when x is a value. *)
let self_exists : term -> prop -> prop option = fun t b ->
  match (Norm.whnf t).elt, b.elt with
  | Valu v, Exis(V,f) ->
     let rec fn c = match (Norm.whnf c).elt with
       | Rest(c,NoBox u) when eq_expr u v -> fn c
       | Memb(u,c)       when eq_expr u t -> Some c
       | _                                -> None
     in
     fn (bndr_subst f v.elt)
  | _                 -> None

let flow_ctxt : ctxt -> Flow_sub.ctxt = fun ctx ->
  let first = match ctx.flow_only with Some f -> f.flow_first | None -> max_int in
  { names = ctx.ctx_names; first; new_uvar = fun s -> new_uvar ctx s }

(* The flow is computed at the end, when the unification variables are known. *)
let flow_later : ctxt -> (unit -> unit) -> unit = fun ctx f ->
  UTimed.(ctx.add_calls := Log.without f :: !(ctx.add_calls))

(* The values of type [a] flow to the variable [x], which is represented by an
   empty product type. *)
let flow_var : ctxt -> prop -> Flow.t -> unit = fun ctx a x ->
  let fn lost () =
    Flow_sub.subtype (flow_ctxt ctx) lost a (Pos.none (Prod(A.empty, x)))
  in
  if x <> Flow.Non then
  match ctx.flow_only with
  | Some f -> fn f.flow_lost ()
  | None   -> flow_later ctx (fn ignore)

(* The compiler can keep a machine integer in a register if its type is known, even when the field [l] has other
   values elsewhere. The same position may have several types, for instance in a macro: [?] is for the other ones. *)
let flow_number : ctxt -> pos -> string -> prop -> unit = fun ctx p l a ->
  let rec kind a = match (Norm.whnf a).elt with
    | Mach k    -> Prim.kind_name k
    | HDef(_,d) -> kind d.expr_def
    | Memb(_,a) -> kind a
    | Rest(a,_) -> kind a
    | _         -> "?"
  in
  let fn () = Flow.annot p (l ^ "=" ^ kind a) in
  if Pos.has_pos p then if ctx.flow_only = None then flow_later ctx fn else fn ()

let rec subtype =
  (* With [~induct:false], the rules are applied to [a] and [b] without looking
     for a schema first. This is how the proof of a schema starts: otherwise,
     we would search again a schema for the same judgment. *)
  let rec subtype : ?induct:bool -> ctxt -> term -> prop -> prop -> sub_proof =
    fun ?(induct=true) ctx t a b ->
    match ctx.flow_only with
    | Some f -> Flow_sub.subtype (flow_ctxt ctx) f.flow_lost a b;
                (t, a, b, Sub_Equal)
    | None   ->
    log_sub "proving the subtyping judgment:";
    log_sub "  %a\n  ⊢ %a\n  ∈ %a\n  ⊆ %a"
      print_pos ctx.positives Print.ex t Print.ex a Print.ex b;
    let a = Norm.whnf a in
    let b = Norm.whnf b in
    log_sub "  %a\n  ⊢ %a\n  ∈ %a\n  ⊆ %a"
      print_pos ctx.positives Print.ex t Print.ex a Print.ex b;
    let (t_is_val, _, ctx) = term_is_value t ctx in
    let ctx = set_subject ctx t in
    let gen_subtype ctx a b = gen_subtype (prove_goals ctx [] t a) a b in
    (* heuristic to instanciate some unification variables *)
    let mu_nu_heuristique : type a. bool -> a sort -> o ex loc ->
                     (a, p) fix_args -> (a, a) bndr -> p ex loc -> pool
      = fun is_mu s1 o1 l1 f b ->
      let unif_ord o =
        match (Norm.whnf o).elt with
        | UVar(O,v) -> uvar_set v o1
        | _ -> ()
      in
      let rec unif_args
              : type a b c d. pool -> (a,b) fix_args -> (c,d) fix_args -> pool
      = fun po l1 l2 ->
          match (l1, l2) with
          | (Ast.Cns(e1,l1), Ast.Cns(e2,l2)) ->
             let (s1, e1) = sort e1 in
             let (s2, e2) = sort e2 in
             begin
               match eq_sort s1 s2 with
               | Eq.Eq          -> let (_, po) = unif_expr_test po e1 e2 in
                                   unif_args po l1 l2
               | Eq.NEq ->
               match (eq_sort s1 V, eq_sort s2 T) with
               | (Eq.Eq, Eq.Eq) -> let (_, po) = unif_expr_test po (Pos.none (Valu e1)) e2 in
                                   unif_args po l1 l2
               | _              ->
               match (eq_sort s1 T, eq_sort s2 V) with
               | (Eq.Eq, Eq.Eq) -> let (_,po) = unif_expr_test po e1 (Pos.none (Valu e2)) in
                                   unif_args po l1 l2
               | _              -> po
             end
          | _ -> po
      in
      let do_fix
          : type b. pool -> b sort -> o ex loc -> (b,b) bndr
                 -> (b,p) fix_args -> pool
        = fun po s o g l2 ->
        unif_ord o;
        match eq_sort s s1 with
        | Eq.Eq  -> let (_,po) = unif_bndr_test po s f g in unif_args po l1 l2
        | Eq.NEq -> po
      in
      let rec fn : pool -> p ex loc -> pool = fun po b ->
        match ((Norm.whnf b).elt, is_mu) with
        | (HDef(s,d)     , _    ) -> fn po d.expr_def
        | (Rest(b,_)     , _    ) -> fn po b
        | (Impl(_,b)     , _    ) -> fn po b
        | (FixM(s,o,g,l2), true ) -> do_fix po s o g l2
        | (FixN(s,o,g,l2), false) -> do_fix po s o g l2
        | _ -> po
      in
      fn ctx.equations b
    in
    try let r =
      (* Same types.  *)
      let (leq, _) = leq_expr ctx.equations ctx.positives a b in
      if leq then
        begin
          log_sub "reflexivity applies";
          ignore (prove_goals ctx [] t a);
          Sub_Equal
        end
      else (
      log_sub "reflexivity does not applies";
      let ctx = if induct then check_adone ctx a b else ctx in
      try find_suitable ctx t true a b with Not_found ->
      match (a.elt, b.elt) with
      (* Unfolding of definitions. *)
      | (HDef(_,d)  , _          ) ->
          let (_, _, _, r) = subtype ctx t d.expr_def b in r
      | (_          , HDef(_,d)  ) ->
          let (_, _, _, r) = subtype ctx t a d.expr_def in r
      (* Universal quantification on the right. *)
      | (_          , Univ(s,f)  ) ->
         if t_is_val then
           let (eps, ctx_names) = uwit ~vis:false ctx.ctx_names s t f in
           let ctx = { ctx with ctx_names } in
           Sub_Univ_r(subtype ctx t a (bndr_subst f eps.elt))
         else
           gen_subtype ctx a b
      (* Existential quantification on the left. *)
      | (Exis(s,f)  , _          ) ->
         if t_is_val then
           let (eps, ctx_names) = ewit ~vis:false ctx.ctx_names s t f in
           let ctx = { ctx with ctx_names } in
           Sub_Exis_l(subtype ctx t (bndr_subst f eps.elt) b)
         else
           gen_subtype ctx a b
      (* Membership on both side, necessary to have
         x \in A < x \in B when A < B *)
      | (Memb(u,c)  , Memb(v,d)  ) when eq_expr u v ->
         if t_is_val then
           try
             let ctx = learn_subject ctx t u in
             Sub_Memb_l(Some(subtype ctx t c d))
           with Contradiction -> Sub_Memb_l(None)
         (* NOTE may need a backtrack because a right rule could work *)
         else gen_subtype ctx a b
      (* Membership on the left. *)
      | (Memb(u,c)  , _          ) ->
         if t_is_val then
           try
             let ctx = learn_subject ctx t u in
             Sub_Memb_l(Some(subtype ctx t c b))
           with Contradiction -> Sub_Memb_l(None)
         (* NOTE may need a backtrack because a right rule could work *)
         else gen_subtype ctx a b
      (* Restriction on the left. *)
      | (Rest(c,e)  , _          ) ->
         if t_is_val then
           begin
             try  Sub_Rest_l(Some(subtype (learn_fact ctx e) t c b))
             with Contradiction -> Sub_Rest_l(None)
           end
          (* NOTE may need a backtrack because a right rule could work *)
          else gen_subtype ctx a b
      (* Implication on the right. *)
      | (_          , Impl(e,c)  ) ->
         if t_is_val then
           begin
             let ctx = local_concls (prove_goals ctx [] t a) in
             try  Sub_Impl_r(Some(subtype (learn_fact ctx e) t a c))
             with Contradiction -> Sub_Impl_r(None)
           end
          (* NOTE may need a backtrack because a right rule could work *)
          else gen_subtype ctx a b
      | (_          , Exis _     ) when t_is_val && self_exists t b <> None ->
         Sub_Exis_r(subtype ctx t a (Stdlib.Option.get (self_exists t b)))
      (* A size is needed to reason by induction. *)
      | (FixM(s,o,f,l), _          ) when t_is_val && is_conv o ->
         let f' = raw_binder "o" true 0 (mk_free O)
                    (fun o -> none (FixM(s,none o,f,l))) in
         let (o', ctx_names) = owmu ctx.ctx_names o t (no_pos,f') in
         let ctx = add_positive { ctx with ctx_names } o o' in
         Sub_FixM_l(false, subtype ctx t (none (FixM(s,o',f,l))) b)
      (* Sized types must first go through [check_sub] below: a schema has to be
         created before unrolling to generalise the arguments of the type. *)
      | (FixM(s,o,f,l), _          ) when not (induct && is_sized a) ->
          if t_is_val then (* avoid creating a witness with a unif var *)
            begin
              let equations = mu_nu_heuristique true s o l f b in
              let ctx = { ctx with equations } in
              let ctx, o' =
                let o = Norm.whnf o in
                match o.elt with
                  Succ o' when Variance.monotone f -> (ctx, o')
                | _ ->
                   let f o = unroll_FixM s (Pos.none o) f l in
                   let f = raw_binder "o" true 0 (mk_free O) f in
                   let (o', ctx_names) = owmu ctx.ctx_names o t (no_pos,f) in
                   let ctx = { ctx with ctx_names } in
                   (add_positive ctx o o', o')
              in
              Sub_FixM_l(false, subtype ctx t (unroll_FixM s o' f l) b)
            end
          else gen_subtype ctx a b
      | (_          , FixN(s,o,f,l)) when not (induct && is_sized b) ->
         if t_is_val then (* avoid creating a witness with a unif var *)
           begin
             let equations = mu_nu_heuristique false s o l f a in
             let ctx = local_concls (prove_goals ctx [] t a) in
             let ctx = { ctx with equations } in
             let ctx, o' =
               let o = Norm.whnf o in
               match o.elt with
                 Succ o' when Variance.monotone f -> (ctx, o')
               | _ ->
                  let f o = unroll_FixN s (Pos.none o) f l in
                  let f = raw_binder "o" true 0 (mk_free O) f in
               let (o', ctx_names) = ownu ctx.ctx_names o t (no_pos, f) in
               let ctx = { ctx with ctx_names } in
               (add_positive ctx o o', o')
             in
             Sub_FixN_r(false, subtype ctx t a (unroll_FixN s o' f l))
            end
          else gen_subtype ctx a b
      | _ ->
      let apply_rules ctx t a b =
        let (_, _, _, r) = subtype ~induct:false ctx t a b in r
      in
      match
        if induct && t_is_val then
          Chrono.add_time check_sub_chrono (check_sub ctx t a) b
        else Sub_New(ctx,(a,b))
      with
      | Sub_Applies prf    -> prf
      | Sub_Schema(ctx,sch,os) ->
         (* We first try a proof for [t] only, using all we know about it. If
            this proof needs [sch] as an induction hypothesis, it raises
            [Need_induction] and we start again for a generic subject. *)
         let st = save_time ctx.equations in
         let concls = !(ctx.concls) in
         begin
           try
             let sub_ihs = (sch, Specific os) :: ctx.sub_ihs in
             apply_rules { ctx with sub_ihs } t a b
           with Need_induction(i) when i = sch.ssch_index ->
             UTimed.Time.rollback st;
             ctx.concls := concls;
             let (a0, b0) = (a, b) in
             let rec generic ctx0 sch os =
               (* Registration of the new top induction hypothesis and call. *)
               add_call ctx0 (sch.ssch_index, os) false;
               (* Instantiation of the schema. *)
               let (spe, v, ctx) = inst_sub_schema ctx0 sch in
               let sub_ihs = (sch, Generic spe.sspe_param) :: ctx.sub_ihs in
               let ctx = { ctx with sub_ihs ; positives = spe.sspe_relat
                                  ; goals = [] ; concls = ref []
                                  ; top_ih = (sch.ssch_index, spe.sspe_param) } in
               let (a, b) = spe.sspe_judge in
               try
                 let (_, _, _, r) =
                   subtype (learn_nobox ctx v) (Pos.none (Valu v)) a b in r
               with Bad_conditions(i,ok) when i = sch.ssch_index ->
                 (* Some conditions are not preserved by the induction. *)
                 UTimed.Time.rollback st;
                 let (ts, cs) = ctx0.subject in
                 let cs = List.filter (Misc.is_about ts) cs in
                 let cs = List.combine (List.rev ok) cs in
                 let cs = List.map snd (List.filter fst cs) in
                 let ctx = { ctx0 with subject = (ts, cs) } in
                 let (sch, os, ctx) = sub_generalise ctx a0 b0 in
                 generic ctx sch os
             in
             generic ctx sch os
         end
      | Sub_New(ctx,(a,b)) when induct && (is_sized a || is_sized b) ->
         apply_rules ctx t a b
      | Sub_New(ctx,(a,b)) ->
      match (a.elt, b.elt) with
      (* Arrow types. *)
      | (Func(t1,a1,b1,l1,f1), Func(t2,a2,b2,l2,f2)) when t_is_val ->
         (* check that totality and lazy agree *)
         log_sub "effect test";
         if not (Effect.sub t1 t2) then raise (Effect_clash a.pos);
         if l1 < l2 then subtype_msg a.pos "Lazy clash";
         log_sub "effect agree";
         Flow.sub f1 f2;
         let ctx = local_concls (prove_goals ctx [] t a) in
         (* build the nobox value witness *)
         begin try
         let w =
           let x = new_var (mk_free V) (Print.get_lambda_name t) in
           unbox (bind_var x
                    (appl no_pos l1 (box t)
                       (valu no_pos (vari no_pos x))))
         in
         (* NOTE : if the "let in" below raise Contradiction, this means that
                   a2 is empty, a2 => b2 is then at least all function and no
                   need to check b1 < b2 *)
         let (wit, ctx) =
           match is_singleton a2 with
           | Some(wit) ->
              let (_,ctx) = learn_value ctx wit a2 in
              (wit, ctx)
           | _ ->
              let (vwit, ctx_names) = vwit ~vis:false
                                        ctx.ctx_names (no_pos, w) a2 b2 in
              let ctx = { ctx with ctx_names } in
              let ctx = learn_nobox ctx vwit in
              let wit = Pos.none (Valu(vwit)) in
              (* learn the equation from a2. *)
              let ctx = learn_equivalences ctx vwit a2 in
              (wit, ctx)
         in
         (* the local term for b1 < b2 *)
         let rwit = Pos.none (Appl(t, wit, l1)) in
         (* if the first function type is total, we can assume that
            the above witness is a value.
            NOTE: we can not build ctx_f now, because we need to use
            ctx first below and it would trigger reset of the pool *)
         let check_right () =
           try
             let (rwit,ctx_f) =
               if Effect.(know_sub t1 []) then
                 let (v,ctx) = learn_value ctx rwit top in
                 (Pos.none (Valu v), ctx)
               else (rwit, ctx)
             in
             Some(subtype ctx_f rwit b1 b2)
           with
             Contradiction -> None
         in
         let is_uvar a = match (Norm.whnf a).elt
           with UVar _ -> true | _ -> false
         in
         let p1, p2 =
           (* heuristic to choose what to check first *)
           match is_singleton a1, is_singleton a2 with
           | Some _, _ | _, Some _
                when not (is_uvar a1) && not (is_uvar a2) ->
              let p1 = subtype ctx wit a2 a1 in
              let p2 = check_right () in
              (p1,p2)
           | _     , _ ->
              let p2 = check_right () in
              let p1 = subtype ctx wit a2 a1 in
              (p1,p2)
         in
         Sub_Func(Some(p1,p2))
         with Contradiction -> Sub_Func(None)
         end
      (* Product (record) types. *)
      | (Prod(fs1,f1), Prod(fs2,f2)) when t_is_val ->
          Flow.sub f1 f2;
          (* the fields of [t] are values *)
          let ctx = try learn_equivalences_term ctx t a
                    with Contradiction -> ctx in
          let ctx_f = local_concls { ctx with goals = [] } in
          let check_field l (_,p,a2) ps =
            let a1 =
              try snd (A.find l fs1) with Not_found ->
              subtype_msg p ("Product clash on label " ^ l ^ "...")
            in
            let t = unbox (t_proj no_pos (box t) [no_pos, Pos.none l]) in
            let p = subtype ctx_f t a1 a2 in
            p::ps
          in
          (** NOTE: subtype fields with unification variables not under
              fixpoint first to allow for inductive proof *)
          let count l a2 =
            nb_vis_uvars a2
            + (try nb_vis_uvars (snd (A.find l fs1)) with Not_found -> 0)
          in
          let fs2 = A.mapi (fun l (p,a2) -> (count l a2, p, a2)) fs2 in
          let fs2 = A.sort (fun (n,_,_) (m,_,_) -> m - n) fs2 in
          let ps = A.fold check_field fs2 [] in
          (* the goals may need what we learned from the fields *)
          let cs = !(ctx_f.concls) in
          ctx.concls := cs @ !(ctx.concls);
          ignore (prove_goals ctx (List.rev cs) t a);
          Sub_Prod(ps)
      (* Arrays. *)
      | (Arra(s1,i1,a1), Arra(s2,i2,a2)) when t_is_val && (s1 = s2 || s2 = Prim.Part) ->
          if not (eq_expr ~strict:false i1 i2) then subtype_msg a.pos "The types of the indexes are different";
          let ctx = local_concls (prove_goals ctx [] t a) in
          gen_subtype ctx a1 a2
      (* Disjoint sum types. *)
      | (DSum(cs1,f1), DSum(cs2,f2)) when t_is_val ->
          Flow.sub f1 f2;
          (* NOTE: then next line can not raise contradiction, t_is_val !*)
          let (wit, ctx) = try learn_value ctx t a
                           with Contradiction -> assert false
          in
          (* the goals that do not need a reasoning by cases are proved once *)
          let goals = List.filter (fun e -> not (is_provable ctx e)) ctx.goals in
          let ctx = { ctx with goals } in
          let check_variant c (_,p,a1) ps =
            try
              Raw.test_constructor (in_pos p c);
              let ctx = local_concls ctx in
              let cwit = vdot wit c in
              let (vwit, ctx) = learn_value ctx cwit a1 in
              let ctx =
                let t1 = Pos.none (Valu(Pos.none (Cons(Pos.none c, vwit)))) in
                learn ctx (Equiv(t1,true,t))
              in
              let a2 =
                try snd (A.find c cs2) with Not_found ->
                  if A.length cs1 = 1 then
                    subtype_msg p ("Sum clash on constructor " ^ c ^ ". May be you misspelled " ^c)
                  else
                    subtype_msg p ("Sum clash on constructor " ^ c ^ "...")
              in
              let p = subtype ctx (Pos.none (Valu vwit)) a1 a2 in
              p::ps
            with Contradiction -> (t,a1,a1,Sub_Scis)::ps
          in
          (** NOTE: subtype fields with unification variables not under
              fixpoint first to allow for inductive proof *)
          let count c a1 =
            nb_vis_uvars a1
            + (try nb_vis_uvars (snd (A.find c cs2)) with Not_found -> 0)
          in
          let cs1 = A.mapi (fun c (p,a1) -> (count c a1, p, a1)) cs1 in
          let cs1 = A.sort (fun (n,_,_) (m,_,_) -> m - n) cs1 in
          let ps = A.fold check_variant cs1 [] in
          Sub_DSum(ps)
      (* Universal quantification on the left. *)
      | (Univ(s,f)  , _          ) ->
          if t_is_val then (* avoid creating a witness with a unif var *)
            let u = new_uvar ctx s in
            Flow_data.add_inst s f u;
            (* the goals may be a consequence of the instance *)
            let b = rest_goals ctx b in
            let ctx = { ctx with goals = [] } in
            Sub_Univ_l(subtype ctx t (bndr_subst f u.elt) b)
          else gen_subtype ctx a b
      (* Existential quantification on the right. *)
      | (_          , Exis(s,f)  ) ->
          if t_is_val then (* avoid creating a witness with a unif var *)
            let u = new_uvar ctx s in
            Flow_data.add_inst s f u;
            Sub_Exis_r(subtype ctx t a (bndr_subst f u.elt))
          else gen_subtype ctx a b
      (* Mu right and Nu Left, infinite case. *)
      | (_          , FixM(s,o,f,l)) when is_conv o ->
          Sub_FixM_r(true, subtype ctx t a (unroll_FixM s o f l))
      | (FixN(s,o,f,l), _          ) when is_conv o ->
          Sub_FixN_l(true, subtype ctx t (unroll_FixN s o f l) b)
      (* Mu right and Nu left rules, general case. *)
      | (_          , FixM(s,o,f,l)) ->
         let u = opred ctx o in
         let prf = subtype ctx t a (unroll_FixM s u f l) in
         if not (Ordinal.less_ordi ctx.positives u o) then
           subtype_msg b.pos "ordinal not suitable (μr rule)";
         Sub_FixM_r(false, prf)
      | (FixN(s,o,f,l), _          ) ->
         let u = opred ctx o in
         let prf = subtype ctx t (unroll_FixN s u f l) b in
         if not (Ordinal.less_ordi ctx.positives u o) then
           subtype_msg b.pos "ordinal not suitable (νl rule)";
         Sub_FixN_l(false, prf)
      (* Membership on the right. *)
      | (_          , Memb(u,b)  ) when t_is_val ->
         begin
           let st = save_time ctx.equations in
           let e = Equiv(t,true,u) in
           try
             prove_rel ctx e;
             (fun () -> Sub_Memb_r(subtype ctx t a b))
           with
             Failed_to_prove _ ->
             (fun () ->
               UTimed.Time.rollback st;
               let prf = subtype ctx t a b in
               prove_rel ctx e;
               Sub_Memb_r(prf))
         end ()
      (* Restriction on the right: its proof is delayed, because it may need to
         reason by cases or by induction. *)
      | (_          , Rest(c,e)  ) ->
         let ctx = { ctx with goals = e :: ctx.goals } in
         Sub_Rest_r(Some(subtype ctx t a c))
      (* Implication on the left. *)
      | (Impl(e,c)   , _        ) ->
         (* same remark as above *)
         if rel_uvars e = [] then
           begin
             prove_rel ctx e;
             Sub_Impl_l(Some(subtype ctx t c b))
           end
         else
           begin
             let prf =
               try  Some(subtype (learn (local_concls ctx) e) t c b)
               with Contradiction -> None
             in
             prove_rel ctx e;
             Sub_Impl_l(prf)
           end
      (* Fallback to general witness. *)
      | (_          , _          ) when not t_is_val ->
         log_sub "general subtyping";
         gen_subtype ctx a b
      (* No rule apply. *)
      | (DSum(m,_)  , _          ) when A.length m = 1 ->
         log_sub "no rule to apply";
         let c = List.hd (A.keys m) in
         subtype_msg no_pos ("No rule applies, maybe you misspelled "^c)
      | _                          ->
         log_sub "no rule to apply";
         subtype_msg no_pos "No rule applies")
    in
    (t, a, b, r)
    with
    | Contradiction      -> assert false
    | Need_induction _ | Bad_conditions _ as e -> raise e
    | e                  -> subtype_error t a b e
  in
  fun ctx t a b -> Chrono.add_time sub_chrono (subtype ctx t a) b

(* What is learned in each branch of a case or a totality. *)
and auto_branches : ctxt -> prop -> pool -> Auto.blocked -> Auto.branch list option =
  fun ctx ty po b ->
    Timed.Time.rollback po.time;
    let st = UTimed.Time.save () in
    let goals = ref [] in
    let get_goal name ctx _ _ = goals := (name, ctx.pretty) :: !goals in
    let goal name _ _ = box (none (Goal(T,"auto",Auto (get_goal name)))) in
    let closed = ref [] in
    let auto = { ctx.auto with auto = false; closed } in
    (* the memo is for the term of the user *)
    let memo = (empty_memo_tbl (), []) in
    (* these terms are not executed: they must have a value *)
    let ctx = { ctx with equations = po; auto; memo; totality = Effect.bot } in
    let t = unbox (Auto.step_term b (box (Auto.term b)) goal) in
    match type_term ctx t ty with
    | exception (Failed_to_prove _ | Type_error _ as e) when not (is_break e) ->
       UTimed.Time.rollback st; None
    | _ ->
       let branch complete (name, ps) =
         Auto.{ name; facts = since ctx.pretty ps; complete } in
       Some (List.map (branch false) !closed @ List.map (branch true) !goals)

(* Prove [t : ty], that failed with the exception [exn], using cases and
   totalities. *)
and auto_prove : ctxt -> exn -> term -> prop -> typ_proof  =
  fun ctx exn t ty ->
    let {doing; clvl; tlvl; last; _} = ctx.auto in
    let (rel, bls) = match exn with Failed_to_prove(rel,bls) -> (rel, bls)
                                  | _ -> assert false
    in
    Auto.log_aut "entering auto_prove (%b, %s, %s) (%a : %a)\n   "
      doing (Print.level clvl) (Print.level tlvl) Print.ex t Print.ex ty;
    let ctx = { ctx with auto = { ctx.auto with doing = true } } in
    let names = ctx.ctx_names in
    let goal_facts = Auto.since ctx.pretty !last in
    (* the term is typed again to find the unification variables *)
    let rec blocked_exn = function
      | Failed_to_prove(_,bls)                     -> bls
      | Type_error(_,_,e) | Subtype_error(_,_,_,e) -> blocked_exn e
      | _                                          -> []
    in
    let retype blocked po =
      let auto = { ctx.auto with auto = false; blocked } in
      match type_term { ctx with equations = po; auto } t ty with
      | _                                                -> None
      | exception (Failed_to_prove _ | Type_error _ as e) when not (is_break e) ->
         Some (blocked_exn e)
    in
    let learn_goal rel po =
      snd (Equiv.learn (Auto.replay names po goal_facts) rel) in
    let is_enough () = match learn_goal rel ctx.equations with
      | exception Contradiction -> true
      | po                      -> retype false po = None
    in
    let deny = match rel with
      | Equiv(e,b,u)
           when Auto.is_qed t && uvars e = [] && uvars u = []
                && Auto.attempt ctx.equations is_enough ->
         (* for [qed] with nothing else to prove, the pool is enough *)
         Some (learn_goal (Equiv(e,not b,u)))
      | _ -> None
    in
    (* when denied, the goal gives a contradiction by itself *)
    let (state, proved) =
      if deny = None then (retype true, fun po -> retype false po = None)
      else ((fun po -> Some (Auto.blocked_for po rel)), fun _ -> false)
    in
    let problem c t =
      Auto.{ names; root = since [] ctx.pretty; deny; state; proved
           ; typed = auto_branches ctx ty; c_max = c; t_max = t
           ; c_worst = ref c; t_worst = ref t
           ; c_short = ref false; t_short = ref false }
    in
    let st = save_time ctx.equations in
    let search () =
      if Auto.is_hopeless ctx.equations rel bls then raise (Auto.No_level(false,(0,0)));
      Auto.(search_levels problem ctx.equations bls (all_levels clvl tlvl))
    in
    (* type a proof, given as a function of the term at the end of the branches *)
    let check p =
      UTimed.Time.rollback st;
      let auto = { ctx.auto with auto = false } in
      let t' = p t in
      Auto.log_aut "checking the proof %a" Print.ex t';
      let memo = (empty_memo_tbl (), []) in
      (* only [t] is executed: the terms that are added must have a value. A proof that was saved may
         have been found for other types. *)
      if not Effect.(know_sub ctx.totality []) then
        begin
          let st = UTimed.Time.save () in
          let goal = none (Goal(T, "auto", Auto (fun _ _ _ -> ()))) in
          ignore (type_term { ctx with auto; memo; totality = Effect.bot } (p goal) ty);
          UTimed.Time.rollback st
        end;
      let memo = (empty_memo_tbl (), []) in
      let r =
        try type_term { ctx with auto; memo } t' ty
        with Failed_to_prove _ as e -> type_error (E(T,t)) ty e
      in
      if auto.verbose && !verbose > Silent then
        begin
          Format.printf "@[<v>proof found by auto";
          if has_pos t.pos then
            Format.printf " at %a" Pos.print_short_pos t.pos;
          let text = Pos.source_text t.pos in
          Format.printf "@,%a@]@." (Auto.print_proof names t text) p
        end;
      r
    in
    let used (c,t) =
      let {cused; tused; _} = ctx.auto in
      cused := max !cused c; tused := max !tused t
    in
    let failed () =
      UTimed.Time.rollback st;
      type_error ~auto:doing (E(T,t)) ty exn
    in
    (* before the search, that may instantiate unification variables *)
    let goal = memo_goal (Auto.since [] ctx.pretty) t ty in
    let new_proof () =
      match search () with
      | exception Auto.No_level(more,l) ->
         used l;
         begin
           match clvl, tlvl with
           | Some c, Some t ->
              add_proof ctx.proofs goal (Failed(c,t))
           | _              ->
              if Auto.is_qed t then
                wrn_msg "no proof found by auto, %s at\n%a"
                  (if more then "with levels up to "
                                ^ string_of_int Auto.max_levels
                   else "other levels are useless")
                  Pos.print_wrn_pos t.pos
         end;
         failed ()
      | (l, p)                       ->
         let p t = Auto.to_term t p in
         let r = check p in
         used l; add_proof ctx.proofs goal (Proof(l,p)); r
    in
    let prove () =
      match find_proof ctx.proofs goal, clvl, tlvl with
      | Some (Failed(c,t) as r), Some c', Some t' when c >= c' && t >= t' ->
         used (c',t'); add_proof ctx.proofs goal r; failed ()
      | Some (Proof((c,t as l),p) as r), Some c', Some t' when c <= c' && t <= t' ->
         begin
           match check p with
           | res -> used l; add_proof ctx.proofs goal r; res
           | exception e when not (is_break e) -> new_proof ()
         end
      | _ -> new_proof ()
    in
    if doing then prove () else warn_slow t.pos (Chrono.add_time auto_chrono prove)

and gen_subtype : ctxt -> prop -> prop -> sub_rule =
  fun ctx a b ->
    match ctx.flow_only with
    | Some f -> Flow_sub.subtype (flow_ctxt ctx) f.flow_lost a b; Sub_Equal
    | None   ->
    let ctx = local_concls ctx in
    let (eps, ctx_names) = vwit ~vis:false ctx.ctx_names idt_valu a b in
    let ctx = { ctx with ctx_names } in
    let ctx = learn_nobox ctx eps in
    let wit = Pos.none (Valu eps) in
    Sub_Gene(subtype ctx wit a b)

and check_adone : ctxt -> prop -> prop -> ctxt = fun ctx a b ->
  let gn (SA(s1,f1,s2,f2) as sa) =
    let eq (SA(t1,g1,t2,g2),n) =
      match (eq_sort s1 t1, eq_sort s2 t2) with
      | (Eq.Eq, Eq.Eq) -> f1 == g1 && f2 == g2
      | (_    , _    ) -> false
    in
    let n = try snd (List.find eq ctx.sub_adone) with Not_found -> 0 in
    if n >= !sub_max then
      begin
        log_sub "loop detected";
        raise (No_subtyping_IH (bndr_name f1, bndr_name f2))
      end;
    { ctx with sub_adone = (sa, n+1) :: ctx.sub_adone }
  in
  let rec fn a b =
    match ((Norm.whnf a).elt, (Norm.whnf b).elt) with
    | (HDef(_,d)      , _              ) -> fn d.expr_def b
    | (_              , HDef(_,d)      ) -> fn a d.expr_def
    | (FixM(s1,_,f1,_), FixM(s2,_,f2,_)) -> gn (SA(s1,f1,s2,f2))
    | (FixM(s1,_,f1,_), FixN(s2,_,f2,_)) -> gn (SA(s1,f1,s2,f2))
    | (FixN(s1,_,f1,_), FixM(s2,_,f2,_)) -> gn (SA(s1,f1,s2,f2))
    | (FixN(s1,_,f1,_), FixN(s2,_,f2,_)) -> gn (SA(s1,f1,s2,f2))
    | (_              , _              ) -> ctx
  in
  fn a b

and find_suitable ctx t manual a b =
  let (goals, b) = split_rest b in
  let ctx = { ctx with goals = goals @ ctx.goals } in
  let ihs = ctx.sub_ihs in
  let ihs_nb = List.length ihs in
  log_sub "there are %i potential subtyping induction hypotheses" ihs_nb;
  (* first hypothesis that is only rejected because of its conditions *)
  let rejected = ref None in
  let rec fn ihs =
    match ihs with
    | (_,Specific _)::ihs -> fn ihs
    | (ih,k)::ihs when manual = (k = Manual) ->
        begin
          try
            (* Elimination of the schema, and unification with goal type. *)
            let v = match (Norm.whnf t).elt with
              | Valu v -> v
              | _      -> match to_value t ctx.equations with
                          | (Some v, _) -> v
                          | (None  , _) -> raise Exit
            in
            let spe = elim_sub_schema ctx ih v in
            let (a0, b0) = spe.sspe_judge in
            (* The conditions of the hypothesis must be proved, and its
               conclusions are learned. *)
            let (cs, a0) = split_rest a0 in
            let (concls, b0) = split_rest b0 in
            (* Check if schema applies. *)
            if not (UTimed.pure_test
                      (fun () ->
                        let (b1, po) =
                          leq_expr ctx.equations ctx.positives b0 b
                        in
                        let (b2, po) =
                          leq_expr po ctx.positives a a0
                        in
                        b1 && b2 && not (same_sizes k spe) &&
                          (let ok = List.map (is_provable ctx) cs in
                           List.for_all (fun b -> b) ok ||
                             begin
                               if !rejected = None then
                                 rejected := Some (ih.ssch_index, ok);
                               false
                             end) &&
                          (try ignore (prove_goals ctx concls t a); true
                           with Failed_to_prove _ -> false))
                      ())
            then raise Exit;
            (* Check positivity of ordinals. *)
            let ok =
              let fn (o,_) = Ordinal.is_pos ctx.positives o in
              let gn (o1,o2) = Ordinal.less_ordi ctx.positives o2 o1 in
              List.for_all fn spe.sspe_relat && List.for_all gn spe.sspe_relat
            in
            if not ok then raise Exit;
            (* Add call to call-graph and build the proof. *)
            log_sub "%i subtyping induction hypotheses applies"
              (ihs_nb - List.length ihs);
            add_call ctx (ih.ssch_index, spe.sspe_param) true;
            ctx.concls := concls @ !(ctx.concls);
            Sub_Ind(ih)
          with Exit -> fn ihs
        end
    | _::ihs -> fn ihs
    | []      ->
       match !rejected with
       | Some(i,ok) when not manual -> raise (Bad_conditions(i,ok))
       | _                          -> raise Not_found
  in
  fn ihs

(* Test if a schema is used with exactly the sizes of its own proof. This use can
   not be well-founded, even through the proof of other schemas. *)
and same_sizes : sub_ih -> sub_specialised -> bool = fun k spe ->
  match k with
  | Manual                     -> false
  | Generic sizes | Specific sizes ->
     Array.for_all2 (fun o1 o2 -> eq_expr o1 o2) sizes spe.sspe_param

(* Test if "a ⊂ b" is an instance of a schema, whatever the subject is, with the
   sizes of its own proof if [same] is true and other sizes otherwise. *)
and is_instance : ctxt -> bool -> prop -> prop
                  -> sub_schema * sub_ih -> bool =
  fun ctx same a b (ih, k) ->
  let test () =
    let spe = elim_sub_schema ctx ih (new_uvar ctx V) in
    let (a0, b0) = spe.sspe_judge in
    let (_, a0) = split_rest a0 in
    let (_, b0) = split_rest b0 in
    let (_, b) = split_rest b in
    let (b1, po) = leq_expr ctx.equations ctx.positives b0 b in
    b1 && fst (leq_expr po ctx.positives a a0) && same_sizes k spe = same
  in
  (* [leq_expr] goes back to this time: we must not save a later one. *)
  Timed.Time.rollback ctx.equations.time;
  UTimed.pure_apply test ()

and check_sub : ctxt -> term -> prop -> prop -> check_sub = fun ctx t a b ->
  (* Looking for potential induction hypotheses. *)
  (* Function for finding a suitable induction hypothesis. *)
  try Sub_Applies(find_suitable ctx t false a b)
  with Not_found ->
        (* We already are in the proof of this judgment. *)
        if List.exists (is_instance ctx true a b) ctx.sub_ihs then
          Sub_New(ctx,(a,b))
        else
        let needed ih = match snd ih with
          | Specific _ -> is_instance ctx false a b ih
          | _          -> false
        in
        match List.find needed ctx.sub_ihs with
        | (ih,_)              -> raise (Need_induction ih.ssch_index)
        | exception Not_found ->
        (* No matching induction hypothesis. *)
        let no_uvars () =
          uvars ~ignore_epsilon:true a = [] &&
          uvars ~ignore_epsilon:true b = [] &&
          List.for_all (fun e -> rel_uvars e = []) ctx.goals
        in
        log_sub "no suitable induction hypothesis";
        match a.elt, b.elt with
        (* TODO #5 to avoid the restriction no_uvars () below,
           subml introduces unification variables parametrised by the
           generalised ordinals *)
        | (FixM _, _     )
        | (_     , FixN _)
        | (FixN _, _     )
        | (_     , FixM _)
        | (DSum _, DSum _)
        | (Prod _, Prod _) when no_uvars () ->
           (* Construction of a new schema. *)
           let (sch, os, ctx) = sub_generalise ctx a b in
           log_sub "the schema has %i arguments" (Array.length os);
           log_sub "  %a" Print.print_sub_sch sch;
           Sub_Schema(ctx, sch, os)
        | _ ->
           Sub_New(ctx, (a, b))

and check_sub_proof ctx v p =
  let not_arrow a =
    match (Norm.whnf a).elt with
    | Func _ -> false
    | _      -> true
  in
  let not_arrow_bind f =
    let (_,a) = bndr_open f in
    not_arrow a
  in
  let rec fn
    : prop -> (o var list * any_var list * rel list * v var * prop * prop) =
    fun a -> match a.elt with
    | Univ(s,f) when not_arrow_bind f ->
       let (v,b) = bndr_open f in
       let (ords,params,rel,subj,a1,a2) = fn b in
       (match eq_sort s O, v with
       | Eq , v -> (v::ords, params,rel,subj,a1,a2)
       | NEq, v -> (ords, AVar(s,v)::params,rel,subj,a1,a2))
    | Impl(r,b) ->
       let (ords,params,rel,subj,a1,a2) = fn b in
       (ords,params,r::rel,subj,a1,a2)
    | Univ(V,f) ->
       let (v,b) = bndr_open f in
       let chck e = match e.elt with
         | Valu{elt = Vari(_,v'); _} -> eq_vars v v'
         | _                         -> false
       in
       let (a1,a2) = match (Norm.whnf b).elt with
         | Func(eff,{elt=Memb(v1,a1);_},
                {elt=Memb(v2,a2);_},laz,_) when chck v1 && chck v2 -> (a1,a2)

         | _ ->
            raise (Bad_subtyping a)
       in
       ([],[],[],v,a1,a2)
    | _ -> raise (Bad_subtyping a)

  in
  let (ords,params,rel,subj,a1,a2) = fn (Norm.whnf p) in
  let a1 = List.fold_left (fun a1 r -> none (Rest(a1,r))) a1 rel in
  let j = cst subj (Mapper.lift a1) (Mapper.lift a2) in
  let j = List.fold_right (fun (AVar(s,v)) j -> bnd_var s v j) params j in
  let ords = Array.of_list ords in
  let ssch_judge = unbox (Bindlib.bind_mvar ords j) in
  let names = mbinder_names ssch_judge in
  let ssch_index = Scp.create_symbol ctx.callgraph "$" names in
  let ssch_relat = [] (* TODO: add relation between ordinals *) in
  let sch = { ssch_index; ssch_relat; ssch_judge } in
  let ctx = { ctx with sub_ihs = (sch,Manual) :: ctx.sub_ihs } in
  let (spe, _, ctx_v) = inst_sub_schema ctx sch in
  let ctx = add_path (Ap R) ctx in
  let ctx_v = add_path (Ap L) ctx_v in
  let ctx_v = {ctx_v with positives = spe.sspe_relat;
                          top_ih = (sch.ssch_index, spe.sspe_param)} in
  let prf = type_valu ctx_v v p in (* infer a type to learn equivalences *)
  (ctx, prf)

and has_loop : prop -> bool =
  fun c ->
    let rec fn a =
      let a = Norm.whnf a in
      match a.elt with
      | HDef(_,e) -> fn e.expr_def
      | Impl(c,a) -> fn a
      | Rest(a,c) -> fn a
      | Univ(s,f) -> let t = bndr_term f in fn t
      | Exis(s,f) -> let t = bndr_term f in fn t
      | Memb(_,a) -> fn a
      | Func(t,_,a,_,_) -> Effect.(know_present Loop t) || fn a
      | _         -> false
    in fn c

and check_fix
    : ctxt -> term -> (t, v) bndr -> prop -> unit -> typ_proof =
  fun ctx t b c ->
  (* Looking for potential induction hypotheses. *)
  let ihs = Buckets.find b ctx.fix_ihs in
  log_typ "there are %i/%i potential fixpoint induction hypotheses"
    (List.length ihs) (Buckets.length ctx.fix_ihs);
  (* Function for finding a suitable induction hypothesis. *)
  let rec find_suitable ihs =
    match ihs with
    | ih::ihs ->
       begin
         try
           (* An induction hypothesis has been found. *)
           let spe = elim_fix_schema ctx ih in
           (match ctx.delim with
            | Some i when not (List.memq ih i.fixs || Pure.pure (snd spe.fspe_judge)) -> outside_delim t c
            | _                                                                       -> ());
           log_typ "an induction hypothesis has been found, trying";
           log_typ "   %a\n < %a" Print.ex (snd spe.fspe_judge) Print.ex c;
           let prf =
             Chrono.add_time sub_chrono
               (subtype ctx t (snd spe.fspe_judge)) c
           in
           log_typ "it matches\n%!";
           (* Do we need to check for termination *)
           let safe =
             ih.fsch_safe || not Effect.(present Loop ctx.totality)
           in
           (* Add call to call-graph and build the proof. *)
           if safe then
             add_call ctx (ih.fsch_index, spe.fspe_param) true;
           (t, c, Typ_Ind(ih,prf))
         with Subtype_error _ | Exit as e when not (is_break e) -> find_suitable ihs
       end
    | []      ->
       (* No matching induction hypothesis. *)
       log_typ "no suitable induction hypothesis";
       type_error (E(T,t)) c (No_typing_IH(bndr_name b))
  in
  if ihs = [] then
    begin
      (* Construction of a new schema. *)
      (* Do we need to check for termination *)
      let safe = not (has_loop c) in
      let (sch, os) = fix_generalise safe ctx b c in
      (* Registration of the new top induction hypothesis and call. *)
      add_call ctx (sch.fsch_index, os) false;
      (* Recording of the new induction hypothesis. *)
      log_typ "the schema has %i arguments" (Array.length os);
      let ctx = { ctx with fix_ihs = Buckets.add b sch ctx.fix_ihs } in
      let ctx = in_delim (fun i -> { i with fixs = sch :: i.fixs }) ctx in
      (* Instantiation of the schema. *)
      let (spe, ctx) = inst_fix_schema ctx sch os in
      let ctx = {ctx with top_ih = (sch.fsch_index, spe.fspe_param)} in
      (* Unrolling of the fixpoint and proof continued. *)
      let v = bndr_subst b t.elt in
      (fun () ->
        Chrono.add_time type_chrono (type_valu ctx v) (snd spe.fspe_judge))
    end
  else
    let res = find_suitable ihs in (fun () -> res)

(** function building the relations between ordinals *)
and get_relat  : ordi array -> (int * int) list =
  fun os ->
    let l = ref [] in
    Array.iteri (fun i o ->
      let rec gn o = match (Norm.whnf o).elt with
        | OWMu{valu={contents = (o',_,_)}}
        | OWNu{valu={contents = (o',_,_)}}
        | OSch(_,Some o',_) ->
           (try hn (Array.length os - 1) o' with Not_found -> gn o')
        | _ -> ()
      and hn j o' =
        if eq_expr o' os.(j) then l:= (j,i)::!l
        else if j > 0 then hn (j-1) o' else raise Not_found
      in
      gn o
      ) os;
    !l

(* Generalisation (construction of a fix_schema). *)
and sub_generalise : ctxt -> prop -> prop -> sub_schema * ordi array * ctxt =
  fun ctx b c ->
    (* Extracting ordinal parameters from the goal type. *)
    let (subj, cs) = ctx.subject in
    let c = rest_goals ctx c in
    let (ssch_judge, os, equations) =
      Misc.bind2_ordinals ctx.equations b c subj (List.rev cs)
    in

    (* build the relations *)
    let ssch_relat = get_relat os in
    (* only keep the relations with a positive ordinals *)
    let is_posit (i,_) = Ordinal.is_pos ctx.positives os.(i) in
    let ssch_relat = List.filter is_posit ssch_relat in

    (* Build the judgment. *)
    (* Output.bug_msg "Schema: %a" Print.omb omb;*)

    (* Ask for a fresh symbol index. *)
    let ssch_index =
      let names = mbinder_names ssch_judge in
      Scp.create_symbol ctx.callgraph "$" names
    in
    (* Assemble the schema. *)
    ({ssch_index ; ssch_relat ; ssch_judge}, os, {ctx with equations })

(* Generalisation (construction of a fix_schema). *)
and fix_generalise
    : bool -> ctxt -> (t, v) bndr -> prop -> fix_schema * ordi array
  = fun safe ctx b c ->
    (* Extracting ordinal parameters from the goal type. *)
    let (omb, os) =
      if safe then Misc.bind_spos_ordinals c
      else Misc.fake_bind c
    in

    (* Build the judgment. *)
    (* Output.bug_msg "Schema: %a" Print.omb omb; *)
    let fsch_judge = (b, omb) in
    (* Ask for a fresh symbol index. *)
    let fsch_index =
      let name  = (bndr_name b).elt in
      let names = mbinder_names omb in
      Scp.create_symbol ctx.callgraph name names
    in
    (* Assemble the schema. *)
    ({fsch_index ; fsch_judge ; fsch_safe = safe }, os)

(* Elimination of a schema using ordinal unification variables. *)
and elim_fix_schema : ctxt -> fix_schema -> fix_specialised =
  fun ctx sch ->
    let arity = mbinder_arity (snd sch.fsch_judge) in
    let fspe_param = Array.init arity (fun _ -> new_uvar ctx O) in
    let xs = Array.map (fun e -> e.elt) fspe_param in
    let a = msubst (snd sch.fsch_judge) xs in
    let fspe_judge = (fst sch.fsch_judge, a) in
    { fspe_param ; fspe_judge }

(* Elimination of a schema using unification variables. *)
and elim_sub_schema : ctxt -> sub_schema -> valu -> sub_specialised =
  fun ctx sch v ->
    let arity = mbinder_arity sch.ssch_judge in
    let sspe_param = Array.init arity (fun _ -> new_uvar ctx O) in
    let xs = Array.map (fun e -> e.elt) sspe_param in
    let rec fn = function
      | Cst(f)   -> subst f v.elt
      | Bnd(s,f) -> fn (subst f (new_uvar ctx s).elt)
    in
    let sspe_judge = fn (msubst sch.ssch_judge xs) in
    let sspe_relat = List.map (fun (i,j) -> (sspe_param.(i),sspe_param.(j)))
                              sch.ssch_relat
    in
    { sspe_param ; sspe_relat; sspe_judge }

(* Instantiation of a schema with ordinal witnesses. *)
and inst_fix_schema : ctxt -> fix_schema -> ordi array
                      -> fix_specialised * ctxt =
  fun ctx sch os ->
    let arity = mbinder_arity (snd sch.fsch_judge) in
    let (eps, ctx_names) = cwit ctx.ctx_names (FixSch sch) in
    let ctx = { ctx with ctx_names } in
    let fn i = osch i None eps in
    let fspe_param = Array.init arity fn in
    let xs = Array.map (fun e -> e.elt) fspe_param in
    let a = msubst (snd sch.fsch_judge) xs in
    let fspe_judge = (fst sch.fsch_judge, a) in
    ({ fspe_param ; fspe_judge }, ctx)

(* Instantiation of a schema with witnesses. The second component of the result
   is the witness for the subject. *)
and inst_sub_schema : ctxt -> sub_schema -> sub_specialised * valu * ctxt =
  fun ctx sch ->
    let arity = mbinder_arity sch.ssch_judge in
    let (eps, ctx_names) = cwit ctx.ctx_names (SubSch sch) in
    let cache = ref [] in
    let rec fn i =
      try List.assoc i !cache with Not_found ->
        let bound = try Some (fn (List.assoc i sch.ssch_relat))
                    with Not_found -> None in
        let res = osch i bound eps in
        cache := (i,res)::!cache;
        res
    in
    let sspe_param = Array.init arity fn in
    let xs = Array.map (fun e -> e.elt) sspe_param in
    let rec fn i = function
      | Cst(f)   -> let v = esch V i eps in (subst f v.elt, v)
      | Bnd(s,f) -> fn (i+1) (subst f (esch s i eps).elt)
    in
    let (sspe_judge, v) = fn 0 (msubst sch.ssch_judge xs) in
    let sspe_relat = List.map (fun (i,j) -> (sspe_param.(i),sspe_param.(j)))
                              sch.ssch_relat
    in
    ({ sspe_param ; sspe_relat; sspe_judge }, v, ctx)

(* Add a call to the call-graph. *)
and add_call : ctxt -> (Scp.index * ordi array) -> bool -> unit =
  fun ctx callee is_rec ->
    let todo () =
      let caller = ctx.top_ih in
      let matrix = build_matrix ctx.callgraph ctx.positives callee caller in
      let callee = fst callee in
      let caller = fst caller in
      Scp.(add_call ctx.callgraph { callee ; caller ; matrix ; is_rec })
    in
    UTimed.(ctx.add_calls := todo :: !(ctx.add_calls))

(* Build a call-matrix given the caller and the callee. *)
and build_matrix : Scp.t -> (ordi * ordi) list ->
                     (Scp.index * ordi array) ->
                     (Scp.index * ordi array) ->
                     Scp.matrix = fun calls pos callee caller ->
  let open Scp in
  let w = Scp.arity (fst callee) calls in
  let h = Scp.arity (fst caller) calls in
  let tab = Array.init h (fun _ -> Array.make w Infi) in
  let square = fst callee = fst caller in

  (* Heuristic: when a size is unknown, the first test that succeeds chooses it. So all the strict comparisons are
     done first, and the diagonal before the other ones. *)
  let pass test v =
    let fn j oj i oi = if tab.(j).(i) = Infi && test pos oi oj then tab.(j).(i) <- v in
    if square then
      Array.iteri (fun j oj -> fn j oj j (snd callee).(j)) (snd caller);
    Array.iteri (fun j oj ->
        Array.iteri (fun i oi -> if not square || i != j then fn j oj i oi)
                    (snd callee)) (snd caller)
  in
  pass Ordinal.less_ordi Min1;
  pass Ordinal.leq_ordi Zero;
  { w ; h ; tab }

and type_valu : ctxt -> valu -> prop -> typ_proof = fun ctx v c ->
  let t = in_pos v.pos (Valu(v)) in
  log_typ "proving the value judgment:\n  %a\n  ⊢ %a\n  : %a"
    print_pos ctx.positives Print.ex v Print.ex c;
  try
  let r =
    match v.elt with
    (* Higher-order application. *)
    | HApp(_,_,_) ->
       let ctx = in_macro ctx v.pos in
       let (_, _, r) = type_valu ctx (Norm.whnf v) c in r
    (* λ-abstraction. *)
    | LAbs(ao,f,l)  ->
       (* build the function type a => b with totality annotation
          tot as a fresh totality variable *)
       begin
         let a =
           match ao with
           | None   -> new_uvar ctx P
           (* the type of the errors of [try] *)
           | Some { elt = Func(e, { elt = Goal _; _ }, b, l, k); pos } ->
              Pos.in_pos pos (Func(e, new_uvar ctx P, b, l, k))
           | Some a -> a
         in
         let b = new_uvar ctx P in
           (* build the witness for typing *)
         let (wit,ctx_names) = vwit ctx.ctx_names f a b in
         try
           let tot = Effect.create () in
           if l <> NoLz then ignore (Effect.absent CallCC tot);
           if l = Parallel then ignore (Effect.absent Loop tot);
           let ctx = add_var wit { ctx with ctx_names; totality = tot } in
           (* learn now than witness exists: is there are no witness,
              any term is ok! *)
           let ctx = learn_nobox ctx wit in
           (* learn equivalences both for subtyping below and typing *)
           let (c, ctx) =
             try learn_neg_equivalences ctx v (Some wit) c with Contradiction ->
               (* it is never called, but this value still goes somewhere *)
               flow_later ctx (fun () -> flow_term ctx t c); raise Contradiction
           in
           let k = Flow.lam (fst f) v.pos in
           Flow.add_effects k tot;
           if l = NoLz then flow_var ctx a (Flow.var k "");
           let c' = Pos.none (Func(tot,a,b,l,k)) in
           (* check subtyping *)
           let p1 = subtype ctx t c' c in
           (* call typing *)
           let no_use = (bndr_name f).elt = "_" in
           let ctx = add_pretty ctx no_use (Decl(wit,a)) in
           let p2 = type_term ctx (bndr_subst f wit.elt) b in
           Typ_Func_i(p1,p2)
         with Contradiction ->
           warn_unreachable ctx (bndr_subst f wit.elt);
           Typ_Cont
       end
    (* Constructor. *)
    | Cons(d,w)   ->
       begin
         try
           let a = new_uvar ctx P in
           let c' = Pos.none (DSum(A.singleton d.elt (no_pos, a),
                                 Flow.cons v.pos d.elt)) in
           let (c, ctx) = learn_neg_equivalences ctx v None c in
           let p1 = subtype ctx t c' c in
           let p2 = type_valu ctx w a in
           Typ_DSum_i(p1,p2)
         with Contradiction ->
           warn_unreachable ctx t;
           Typ_Cont
       end
    (* Record. *)
    | Reco(m)     ->
        let has_mem k =
          let rec fn u = match (Norm.whnf u).elt with
            | Exis(s,f) -> fn (bndr_term f)
            | Univ(s,f) -> fn (bndr_term f)
            | Memb(_,t) -> fn t
            | Rest(t,_) -> fn t
            | Impl(_,t) -> fn t
            | Prod(m,_) ->
               begin
                 try
                   let (_,t) = A.find k m in
                   match (Norm.whnf t).elt with Memb _ -> true | _ -> false
                 with Not_found -> false
               end
            | _ -> false
          in
          fn c
        in
        let fn l t m =
          let a = new_uvar ctx P in
          let a = if has_mem l then
                    Pos.none (Memb(Pos.none (Valu (snd t)), a))
                  else a
          in
          A.add l (no_pos, box a) m
        in
        let pm = A.fold fn m A.empty in
        begin
          try
            let (c, ctx) = learn_neg_equivalences ctx v None c in
            let c' = unbox (strict_prod no_pos (Flow.reco v.pos) pm) in
            let p1 = subtype ctx t c' c in
            let p2s =
              let fn l (p, v) ps =
                log_typ "Checking field %s." l;
                let (_,a) = A.find l pm in
                let ctx = add_path (Rc l) ctx in
                let p = type_valu ctx v (unbox a) in
              p::ps
              in
              A.fold fn m []
            in
            Typ_Prod_i(p1,p2s)
          with Contradiction ->
            warn_unreachable ctx t;
            Typ_Cont
        end
    (* Array. *)
    | Arry(k,_,vs) ->
       begin
         try
           let (c, ctx) = learn_neg_equivalences ctx v None c in
           let a = new_uvar ctx P in
           let p = subtype ctx t (none (Arra(Prim.Array_,none (Mach k),a))) c in
           Typ_Oper(p, List.map (fun v -> type_valu ctx v a) vs)
         with Contradiction ->
           warn_unreachable ctx t;
           Typ_Cont
       end
    (* Constant machine integer. *)
    | Numb(k,_)   ->
       begin
         try
           let (c, ctx) = learn_neg_equivalences ctx v None c in
           Typ_Oper(subtype ctx t (none (Mach k)) c, [])
         with Contradiction ->
           warn_unreachable ctx t;
           Typ_Cont
       end
    (* Scissors. *)
    | Scis        ->
       begin
         try
           let _ = learn_neg_equivalences ctx v None c in
           if ctx.flow_only <> None then raise Contradiction;
           raise Reachable
         with Contradiction -> Typ_Cont
       end
    (* Coercion. *)
    | Coer(_,v,a) ->
       begin
         try
           let t = Pos.in_pos v.pos (Valu(v)) in
           let (c, ctx) = learn_neg_equivalences ctx v None c in
           let p1 = subtype ctx t a c in
           let p2 = type_valu ctx v a in
           Typ_VTyp(p1,p2)
         with Contradiction ->
           warn_unreachable ctx t;
           Typ_Cont
       end
    (* Such that. *)
    | Such(_,_,r) ->
       begin
         try
           let (a,v) = instantiate ctx r.binder in
           let (c,ctx) = learn_neg_equivalences ctx v None c in
           let (b,wopt,rev) =
             match r.opt_var with
             | SV_None    -> (c                  , Some(t), true)
             | SV_Valu(v) -> (extract_vwit_type v
                             , Some(Pos.none (Valu v)) , false)
             | SV_Stac(s) -> (extract_swit_type s, None, false)
           in
           let _ =
             try
               match (wopt, rev) with
               | (None  , false) -> ignore(gen_subtype ctx b a)
               | (Some t, false) -> ignore(subtype ctx t b a)
               | (Some t, true ) -> ignore(subtype ctx t a b)
               | _               -> assert false
             with Subtype_error _ as e when not (is_break e) -> cannot_unify b a
           in Typ_TSuch(type_valu ctx v c)
         with Contradiction ->
              warn_unreachable ctx t;
              Typ_Cont
       end
    (* Subtyping judgement *)
    | Chck(_,_,_,w) when ctx.flow_only <> None ->
       let (_,_,r) = type_valu ctx w c in r
    | Chck(_,v,a,w) ->
       let (ctx,p) = check_sub_proof ctx v a in
       Typ_Chck(p, type_valu ctx w c)
    (* Witness. *)
    | VWit(w)     ->
        let (_,a,_) = !(w.valu) in
        (match ctx.delim with
         | Some i when not (List.memq w i.vars || Pure.pure a) -> outside_delim t c
         | _                                                   -> ());
        let p = subtype ctx t a c in
        Typ_VWit(p)
    (* Definition. *)
    | HDef(_,d)   ->
        let (_, _, r) = type_valu ctx d.expr_def c in r
    (* Value definition. *)
    | VDef(d)     ->
        begin
          let st = save_time ctx.equations in
          try
            if memo_find ctx.memo = OpDf then raise Exit;
            let p = subtype ctx t d.value_type c in
            Typ_VDef(d,p)
          with
            (* NOTE: some times, defined values like 0 :nat = Zero
               will fail for base case of sized function, this backtracking
               solves the problem and is not too expensive for value only.
               We do not do it for function *)
          | Exit | Subtype_error _ | Failed_to_prove _ | Type_error _ as e
            when not (is_break e) ->
             let e = if e = Exit then Bad_memo else e in
             match d.value_orig.elt with
             | Valu { elt = LAbs _ } -> raise e
             | Valu v
                  when not (Timed.get ctx.equations.time d.value_clos) ->
                begin
                  UTimed.Time.rollback st;
                  let ctx2 = add_path Df ctx in
                  let (_,_,r) = type_valu ctx2 v c in
                  memo_insert ctx.memo OpDf;
                  r
                end
             | _ -> raise e
        end
    (* Goal *)
    | Goal(_,str,NoCB) ->
       print_goal ctx str v.pos c;
       Typ_Goal(str)
    | Goal(_,str,Auto f) ->
       let r  = ref Typ_Cont in
       f ctx r c;
       Typ_Auto r
    | Goal(_,_,_) -> assert false
    (* Constructors that cannot appear in user-defined terms. *)
    | UWit(_)     -> unexpected "∀-witness during typing..."
    | EWit(_)     -> unexpected "∃-witness during typing..."
    | ESch(_)     -> unexpected "schema-witness during typing..."
    | VPtr(_)     -> unexpected "VPtr during typing..."
    | UVar(_)     -> unexpected "unification variable during typing..."
    | Vari(_)     -> unexpected "Free variable during typing..."
    | ITag(_)     -> unexpected "ITag during typing..."
    | FixM(_)     -> invalid_arg "mu in terms forbidden"
    | FixN(_)     -> invalid_arg "nu in terms forbidden"
  in (Pos.in_pos v.pos (Valu(v)), c, r)
  with
  | Failed_to_prove _ as e -> raise e
  | e                      -> type_error (E(V,v)) c e

and do_set_param ctx = function
  | Alvl{t;c;verbose} ->
     let verbose = Option.default ctx.auto.verbose verbose in
     let ctx = { ctx with auto = { ctx.auto with clvl=c; tlvl=t; verbose
                                 ; cused = ref 0
                                 ; tused = ref 0
               } } in
     (ctx, fun () -> ())
  | Verbose_auto verbose ->
     ({ ctx with auto = { ctx.auto with verbose } }, fun () -> ())
  | Logs(s)         ->
     let save = Log.get_enabled () in
     Log.set_enabled s;
     (ctx, fun () -> Log.set_enabled save)
  | Keep(b)         ->
     let save = !Equiv.keep_intermediate in
     Equiv.keep_intermediate := b;
     (ctx, fun () -> Equiv.keep_intermediate := save)

and check_best_auto_lvl ctxt hint =
  match hint.elt with
  | LSet(Alvl{t;c;_}) ->
     let t' = !(ctxt.auto.tused) and c' = !(ctxt.auto.cused) in
     let msg str =
       if has_pos hint.pos then
         wrn_msg "%s auto %d %d sufficient at\n%a" str
           c' t' Pos.print_wrn_pos hint.pos
       else
         wrn_msg "%s auto %d %d sufficient" str c' t'
     in
     begin
       match c, t with
       | Some c, Some t -> if t' < t || c' < c then msg "not best"
       | _              -> msg "levels found:"
     end
  | _ -> ()

(* Heuristic: test if the type of [e] can probably be inferred without its
   context. The type of the argument of a function may still be unknown. *)
and can_infer : type a. a v_or_t -> a ex loc -> bool = fun t e ->
  let e = Norm.whnf e in
  match (t,e.elt) with
  | _, Coer(_,_,a)     -> true
  | _, VWit(w)         -> true
  | _, Appl(t,_,_)     -> can_infer VoT_T t
  | _, Valu(v)         -> can_infer VoT_V v
  | _, Proj(v,_)       -> can_infer VoT_V v
  | _, Cons(_,v)       -> can_infer VoT_V v
  | _, LAbs(_,b,_)     -> can_infer VoT_T (bndr_term b)
  | _, Reco(m)         -> A.for_all (fun _ v -> can_infer VoT_V (snd v)) m
  | _, VDef _          -> true
  | _, FixY _          -> true
  | _, Such(_,_,r)     -> let (a,u) = instantiate (empty_ctxt ()) r.binder in
                          can_infer t u
  | _, Hint(_,t)       -> can_infer VoT_T t
  | _                  -> false

(* same as [auto_closed] when nothing in the body of [f] was reached *)
and close_body ctx f = match f.elt with
  | Valu {elt = LAbs(_,b,_)} ->
     let t = bndr_subst b Scis in
     let fn name (_,f) = auto_closed ctx name (bndr_subst f Scis) in
     begin
       match t.elt with
       | Case(_,m) -> A.iter fn m
       | _         -> auto_closed ctx "" t
     end
  | _                        -> ()

and warn_unreachable ctx t =
  if not (is_scis t) && not ctx.auto.doing then
    begin
      let p = ctx.macro in
      let p = if has_pos p && not (inside t.pos p) then p else t.pos in
      if has_pos p then
        wrn_msg "unreachable code %a" Pos.print_wrn_pos p
      else
        wrn_msg "unreachable code..."

    end;

(* The result of a test at this position. *)
and bool_type pos =
  let p = Flow.loc pos in
  let cons = ["true"; "false"] in
  List.iter (fun c -> Flow.(sub (Con(p,c)) (Ann p))) cons;
  let unit = unbox (strict_prod no_pos Flow.Non A.empty) in
  let add m c = A.add c (no_pos, unit) m in
  none (DSum(List.fold_left add A.empty cons, Flow.Ann p))

and type_array ctx t k o vs c =
  let i = match o with
    | Prim.(Make | Init | New) -> none (Mach k)
    | _                     -> new_uvar ctx P
  in
  let a = new_uvar ctx P in
  let array a = none (Arra(Prim.Array_,i,a)) in
  let part = none (Arra(Prim.Part,i,a)) in
  let tt = none (Valu(none (Cons(none "true", none (Reco A.empty))))) in
  let test o l = Equiv(none (Oper(k, o, l)), true, tt) in
  (* The functions are called several times, but their continuation cannot be: the array
     would be written again after its use. *)
  let func a b =
    let eff = Effect.create ~absent:[CallCC] () in
    if not Effect.(sub eff ctx.totality) then type_error (E(T,t)) c (Illegal_effect Loop);
    none (Func(eff, a, b, NoLz, Flow.app t.pos "array"))
  in
  let between lo hi =
    unbox (exis no_pos (none "i") V (fun x ->
      let x = vari no_pos x in
      let leq x y = equiv (oper no_pos k Prim.Leq [x; y]) true (box tt) in
      rest no_pos (rest no_pos (memb no_pos (valu no_pos x) (box i)) (leq (box lo) x))
        (leq x (box hi))))
  in
  let index t x = none (Rest(i, test (Prim.Array Prim.In) [t; x])) in
  let bound o t x a =
    none (Rest(a, Equiv(none (Oper(k, Prim.Array o, [t])), true, none (Valu x)))) in
  let (res, types) = match (o, vs) with
    | (Prim.Make, _)          -> (array a, [i; i; a])
    | (Prim.Init, [lo;hi;_])  -> (array a, [i; i; func (between lo hi) a])
    | (Prim.New, _)           ->
       let any = unbox (exis no_pos (none "b") P (fun b -> vari no_pos b)) in
       (array any, [array a; i; i])
    | ((Prim.Min | Max), _)   -> (i, [array a])
    | (Prim.In, _)            -> (bool_type t.pos, [array a; i])
    | (Prim.Get, [t;x])       -> (a, [part; index t x])
    | (Prim.Set, [t;x;_])     -> (array a, [array a; index t x; a])
    | (Prim.Modify, _)        ->
       if not Effect.(present NonDet ctx.totality) then
         type_error (E(T,t)) c (Illegal_effect NonDet);
       (array a, [array a])
    | (Prim.Set_part, [t;x;_]) -> (part, [part; index t x; a])
    | (Prim.(Left | Right), _) -> (part, [part; i])
    | (Prim.Join, [t;u;lo;m;hi]) ->
       let next = none (Rest(part, test Prim.(Array Meets) [t; u])) in
       (part, [part; next; bound Prim.Min t lo i; bound Prim.Min u m i; bound Prim.Max u hi i])
    | (Prim.Whole, [t;lo;hi]) ->
       (array a, [part; bound Prim.Min t lo i; bound Prim.Max t hi i])
    | (Prim.Map, _)           -> let b = new_uvar ctx P in (array b, [func a b; array a])
    | (Prim.Meets, _)         ->
       type_error (E(T,t)) c (Unexpected_error "this primitive is only for the proofs")
    | _                       -> assert false
  in
  let p = subtype ctx t res c in
  Typ_Oper(p, List.map2 (type_valu ctx) vs types)

and type_term : ctxt -> term -> prop -> typ_proof = fun ctx t c ->
  log_typ "proving the term judgment:\n  %a\n  ⊢(%a) %a\n  : %a"
          print_pos ctx.positives Print.arrow ctx.totality
          Print.ex t Print.ex c;
  let st = save_time ctx.equations in
  try
  let r =
    match t.elt with
    (* Higher-order application. *)
    | HApp(_,_,_) ->
        let ctx = in_macro ctx t.pos in
        let (_,_,r) = type_term ctx (Norm.whnf t) c in r
    (* Value. *)
    | Valu(v)     ->
        let (_, _, r) = type_valu ctx v c in r
    (* Application or strong application. *)
    | Appl(f,u,l) ->
       begin
         try
           let (c, ctx) = learn_neg_equivalences_term ctx t c in
           (* a fresh unif var for the type of u *)
           let a = new_uvar ctx P in
           let tot = ctx.totality in
           let k = Flow.app t.pos (fun_name f) in
           let rec check_f proof ctx strong a0 =
             let memo = ctx.memo in
             let old_decision = memo_find memo <> Weak in
             let ctx = add_path (Ap L) ctx in
             (* common code to check f *)
             if strong && old_decision then (* strong application *)
               let (a, strong) = (* do not add singleton if it is one *)
                 if is_singleton a <> None then (a0, false)
                 else (Pos.none (Memb(u,a0)), true)
               in
               let nb = !(ctx.uvarcount) in
               let c = Pos.none (Func(tot,a,c,l,k)) in
               let st = save_time ctx.equations in
               try
                 log_typ "trying strong application";
                 let ctx = match proof with
                     (* the search of [auto] chooses what it names *)
                     | Some p when not ctx.auto.doing -> name_arguments ctx p
                     | _                              -> ctx
                 in
                 let (v,ctx) = learn_value ctx u a0 in
                 let ctx = learn_equivalences ctx v a0 in
                 type_term ctx f c
               with Contradiction       -> close_body ctx f;
                                           warn_unreachable ctx f;
                                           (t,c,Typ_Scis)
                  | e when strong && (*can_infer VoT_T f &&*) not (chk_exc e) &&
                             not (is_break e || goal_failed nb f e) ->
                     log_typ "strong application failed (%s)" (Printexc.to_string e);
                     let first = UTimed.Time.save_futur st in
                     UTimed.Time.rollback st;
                     (* less is known: [auto] would fail again, and the time would
                        be exponential in the number of arguments *)
                     let ctx = if other_relation_failed u e then
                                 { ctx with auto = { ctx.auto with auto = false } }
                               else ctx in
                     try check_f proof ctx false a0 with
                     | Contradiction as e                      -> raise e
                     | e' when not (chk_exc e' || is_break e') ->
                        (* less is known here: the first error is the useful one *)
                        ignore (UTimed.Time.return_futur first);
                        raise e
             else
               begin
                 log_typ "trying weak application";
                 let r = type_term ctx f (Pos.none (Func(tot,a,c,l,k))) in
                 memo_insert memo Weak;
                 r
               end
           in
           let (p1,p2,strong) =
             (* when u is not typed and f is, typecheck f first *)
             if can_infer VoT_T f && not (can_infer VoT_T u) then
               (* f will be of type ae => c, with ae = u∈a if we know that u
               has no effect (otherwise it is illegal) *)
               let is_value = match u.elt with Valu _ -> true | _ -> false in
               let strong = is_value || Effect.(know_sub tot []) in
               (* type check f *)
               let p1 = check_f None ctx strong a in
               (* check u *)
               let ctx = add_path (Ap R) ctx in
               let p2 = type_term ctx u a in
               (p1,p2,strong)
             else
               (* it we are not checking for a total application, we
               check with a fresh totality variable. Otherwise, the
               test is_tot bellow might force ctx.totality to Tot.
               tot1 < tot is checked at the end *)
               let ctx_u = if Effect.(know_sub tot []) then ctx else
                             { ctx with totality = Effect.create () } in
               let ctx_u = add_path (Ap R) ctx_u in
               let p2 = type_term ctx_u u a in
               (* If the typing of u was total,
               we can use strong application *)
               let strong = Effect.(not (know_present NonDet ctx_u.totality)
                                    && absent CallCC ctx_u.totality
                                    && absent NonDet ctx_u.totality) in
               if not Effect.(sub ctx_u.totality tot) then
                 raise (Effect_clash f.pos);
               (* type check f *)
               let p1 = check_f (Some p2) ctx strong a in
               (p1,p2,strong)
           in
           if strong then Typ_Func_s(p1,p2) else Typ_Func_e(p1,p2)
         with Contradiction ->
           warn_unreachable ctx t;
           Typ_Cont
       end
    (* Fixpoint *)
    | FixY(b)     ->
       let rec break_univ ctx c =
         match (Norm.whnf c).elt with
         | Univ(O,f) -> let (eps, ctx_names) = uwit ~vis:false ctx.ctx_names O t f in
                        let ctx = { ctx with ctx_names } in
                        break_univ ctx (bndr_subst f eps.elt)
         | _         -> (c, ctx)
       in
       let (c, ctx) = break_univ ctx c in
       begin match ctx.flow_only with
       | Some f ->
          flow_fix ctx f t b c; Typ_Cont
       | None   ->
       let p =
         Chrono.add_time check_fix_chrono (check_fix ctx t b) c ()
       in
       Typ_FixY(p)
       end
    (* μ-abstraction. *)
    | MAbs(b)     ->
       if not Effect.(present CallCC ctx.totality) then
         type_error (E(T,t)) c (Illegal_effect CallCC);
       let (eps, ctx_names) = swit ctx.ctx_names b c in
       let ctx = { ctx with ctx_names } in
       let ctx = match eps.elt with
         | SWit w -> in_delim (fun i -> { i with stacks = w :: i.stacks }) ctx
         | _      -> ctx
       in
       let t = bndr_subst b eps.elt in
       let p = type_term ctx t c in
       Typ_Mu(p)
    (* Named term. *)
    | Name(pi,u)  ->
       if not Effect.(present CallCC ctx.totality) then
          type_error (E(T,t)) c (Illegal_effect CallCC);
        let a = new_uvar ctx P in
        (* type stack before seems better, generate subtyping
           constraints in the correct direction *)
        let p1 = type_stac ctx pi a in
        let p2 = type_term ctx u a in
        Typ_Name(p2,p1)
    (* Projection. *)
    | Proj(v,l)   ->
       flow_number ctx t.pos l.elt c;
       let c = Pos.none (Prod(A.singleton l.elt (no_pos, c),
                             Flow.proj t.pos l.elt)) in
       Typ_Prod_e(type_valu ctx v c)
    (* Case analysis. *)
    | Case(v,m)   ->
       let a = new_uvar ctx P in
       let ctx_v = add_path Cm ctx in
       let p = type_valu ctx_v v a in (* infer a type to learn equivalences *)
       let fn d (p,_) m =
         Raw.test_constructor (in_pos p d);
         let a = new_uvar ctx P in
         A.add d (p,a) m
       in
       let ts = A.fold fn m A.empty in
       let k = Flow.case t.pos in
       A.iter (fun d (_,a) -> flow_var ctx a (Flow.var k d); flow_number ctx t.pos d a) ts;
       let _p1 = subtype ctx (Pos.none (Valu v)) a (Pos.none (DSum(ts,k))) in
       let check d (p,f) ps =
         log_typ "Checking case %s." d;
         let (_,a) = A.find d ts in
         let vd = vdot v d in
         let a0 = Pos.none (Memb(vd, a)) in (* type for witness only *)
         let (wit, ctx_names) = vwit ctx.ctx_names f a0 c in
         let ctx = add_var wit { ctx with ctx_names } in
         let ctx = add_path (Ca d) ctx in
         let t = bndr_subst f wit.elt in
         (try
            let ctx = learn_nobox ctx wit in
            let eq =
              let t1 = Pos.none (Valu(Pos.none (Cons(Pos.none d, wit)))) in
              let t2 = Pos.none (Valu(v)) in
              Equiv(t1,true,t2)
            in
            let ctx = learn ctx eq in
            let ctx = learn_equivalences ctx wit a in
            (fun () -> type_term ctx t c :: ps)
          with Contradiction ->
            auto_closed ctx d t;
            warn_unreachable ctx t;
            (fun () -> (t,c,Typ_Scis)::ps)) ()
       in
       let ps = A.fold check m [] in
       Typ_DSum_e(p,List.rev ps)
    (* Coercion. *)
    | Coer(_,t,a)   ->
       begin
         try
           let (c, ctx) = learn_neg_equivalences_term ctx t c in
           let p1 = subtype ctx t a c in
           let p2 = type_term ctx t a in
           Typ_TTyp(p1,p2)
         with Contradiction ->
           warn_unreachable ctx t;
           Typ_Cont
       end
    (* Such that. *)
    | Such(_,_,r) ->
        let (a,t) = instantiate ctx r.binder in
        let (b,wopt,rev) =
          match r.opt_var with
          | SV_None   -> (c                  , Some(t)                , true )
          | SV_Valu v -> (extract_vwit_type v, Some(Pos.none (Valu v)), false)
          | SV_Stac s -> (extract_swit_type s, None                   , false)
        in
        let _ =
          try
            match wopt, rev with
            | None, _       -> ignore(gen_subtype ctx b a)
            | Some t, false -> ignore(subtype ctx t b a)
            | Some t, true  -> ignore(subtype ctx t a b)
          with Subtype_error _ as e when not (is_break e) -> cannot_unify b a
        in
        let p = type_term ctx t c in
        Typ_TSuch(p)
    (* Subtyping judgement *)
    | Chck(_,_,_,t) when ctx.flow_only <> None ->
       let (_,_,r) = type_term ctx t c in r
    | Chck(_,v,p,t) ->
       let (ctx,p) = check_sub_proof ctx v p in
       Typ_Chck(p, type_term ctx t c)
    (* Definition. *)
    | HDef(_,d)   ->
       let ctx = in_macro ctx t.pos in
       let (_,_,r) = type_term ctx d.expr_def c in r
    (* Goal. *)
    | Goal(_,str,NoCB) ->
       print_goal ctx str t.pos c;
       Typ_Goal(str)
    | Goal(_,str,Auto f) ->
       let r  =ref Typ_Cont in
       f ctx r c;
       Typ_Auto r
    | Goal(_,_,_) -> assert false
    (* Printing. *)
    | Prnt(_)     ->
       let a = unbox strict_unit in
       let p = gen_subtype ctx a c in
       Typ_Prnt(t, a, c, p)
    (* Replacement. *)
    | Repl(t,_) when ctx.flow_only <> None ->
       let (_,_,r) = type_term ctx t c in r
    | Repl(t,u) ->
        (* the type of [u] says nothing about [t] if [u] loops or uses a continuation *)
        let p1 = type_term { ctx with totality = Effect.bot } u (Pos.none (Memb(t,c))) in
        flow_later ctx (fun () -> flow_term ctx t c);
        Typ_Repl(p1)
    | Delm(u)     ->
       let pure = Pure.pure c in
       let ctx =
         if pure then
           begin
             Effect.log_eff "pure";
             let tot1 = Effect.create () in
             assert (Effect.sub ~except:[CallCC] tot1 ctx.totality);
             if ctx.flow_only = None && not (Effect.absent CallCC ctx.totality) then
               raise (Bad_delim (t,"Useless delim"));
             (* the subtypings given by the user may give an impure type *)
             let sub_ihs = List.filter (fun (_,k) -> k <> Manual) ctx.sub_ihs in
             { ctx with totality = tot1; sub_ihs; delim = Some { vars = []; stacks = []; fixs = [] } }
           end
         else raise (Bad_delim (t, "Delim requires pure type"));
       in
       let p = type_term ctx u c in
       Typ_Delm(p)
    | Clck(v) ->
       if not Effect.(present NonDet ctx.totality) then
         type_error (E(T,t)) c (Illegal_effect NonDet);
       List.iter (fun c -> Flow.sub (Flow.clock c) Flow.clock_type) ["Zero"; "S"];
       let a = new_uvar ctx P in
       let p = subtype ctx t (ac_right a v) c in
       let q = type_valu ctx v a in
       Typ_Clck(p,q)
    | Oper(k,Prim.Array o,vs) -> type_array ctx t k o vs c
    | Oper(k,o,vs) ->
       let mach = none (Mach k) in
       let a = match o with
         | Prim.(Add | Sub | Mul | Div | Rem | And | Or | Xor | Shl | Shr | Sqrt | Fma | Bits | Cast _) -> none (Mach (Prim.result k o))
         | Prim.(Lt | Leq | Eq)               ->
            bool_type t.pos
         | Prim.To_nat                        ->
            List.iter (fun c -> Flow.sub (Flow.clock c) Flow.clock_type) ["Zero"; "S"];
            unbox clock_nat
         | Prim.Extern e                      ->
            if e.nondet then ignore Effect.(present NonDet ctx.totality);
            none (Mach (Prim.result k o))
         | Prim.Array _                       -> assert false
       in
       let p = subtype ctx t a c in
       let divisor v =
         let tt = none (Valu(none (Cons(none "true", none (Reco A.empty))))) in
         let zero = none (Numb(k,0L)) in
         let (test, b) = if k.signed then (Oper(k, Prim.Eq, [v; zero]), false)
                         else (Oper(k, Prim.Lt, [zero; v]), true) in
         none (Rest(mach, Equiv(none test, b, tt)))
       in
       let types = match (o, vs) with
         | (Prim.(Div | Rem), [_;v]) when not k.float -> [mach; divisor v]
         | (Prim.Extern e, _)        ->
            let arg (a : Prim.argument) = match a with
              | Number k    -> none (Mach k)
              | Table (k,_) -> none (Arra(Prim.Array_, new_uvar ctx P, none (Mach k))) in
            List.map arg e.args
         | _                         -> List.map (fun _ -> mach) vs
       in
       Typ_Oper(p, List.map2 (type_valu ctx) vs types)
    | Hint({elt = Trust deterministic; _},u) when ctx.flow_only = None ->
       if not deterministic && not Effect.(present NonDet ctx.totality) then
         type_error (E(T,t)) c (Illegal_effect NonDet);
       flow_later ctx (fun () -> flow_term ctx u c);
       Typ_Goal("C")
    | Hint({elt = Axiom; _},u) ->
       (* only the equations are admitted: [u] must have the type without them *)
       let rec strip a = match (Norm.whnf a).elt with
         | Rest(a,_) | Memb(_,a) | Impl(_,a) -> strip a
         | _                                 -> a
       in
       let (_,_,r) = type_term ctx u (strip c) in r
    | Hint(h,u)   ->
       let ctx, restore =
         match h.elt with
         | Eval | Axiom | Trust _ ->
            (ctx, fun () -> ())
         | Sugar ->
            let ctx = { ctx with totality = Effect.bot } in
            let post () = ignore (subtype ctx t c (unbox unit_prod)) in
            (ctx, post)
         | LSet(l) ->
            do_set_param ctx l
         | Close(b,vs) ->
            let st = ctx.equations.time in
            let time = List.fold_left (fun t v -> Timed.set t  v.value_clos b)
                         st vs;
            in
            let equations = { ctx.equations with time } in
            let equations = if b then equations else reinsert_vdef vs equations in
            ({ ctx with equations },
             fun () -> Timed.Time.rollback st);
       in
       (try
          let (_,_,r) = type_term ctx u c in
          check_best_auto_lvl ctx h;
          restore ();
          r
        with e -> restore (); raise e)
    (* Constructors that cannot appear in user-defined terms. *)
    | UWit(_)     -> unexpected "∀-witness during typing..."
    | EWit(_)     -> unexpected "∃-witness during typing..."
    | ESch(_)     -> unexpected "schema-witness during typing..."
    | TPtr(_)     -> unexpected "TPtr during typing..."
    | UVar(_)     -> unexpected "unification variable during typing..."
    | Vari(_)     -> unexpected "Free variable during typing..."
    | ITag(_)     -> unexpected "ITag during typing..."
    | FixM(_)     -> invalid_arg "mu in values forbidden"
    | FixN(_)     -> invalid_arg "nu in values forbidden"
  in (t, c, r)
  with
  | Contradiction      -> assert false
  | Failed_to_prove _ as e when ctx.auto.auto
                       -> UTimed.Time.rollback st; auto_prove ctx e t c
  | e                  -> type_error (E(T,t)) c e

(* A recursive call uses the type of a previous visit of the body, or the body is
   visited again if none of them is compatible with the type of the call. *)
and flow_fix : ctxt -> flow_ctxt -> term -> (t, v) bndr -> prop -> unit =
  fun ctx f t b c ->
  let types () =
    List.rev (List.filter_map (fun (b',a) ->
                  if eq_bndr T b b' then Some a else None) !(f.flow_fixs))
  in
  let visit () =
    let known = types () in
    if not (List.exists (UTimed.pure_test (fun a -> eq_expr a c)) known) then
      if List.length known > !Flow.limit then f.flow_lost () else
      begin
        UTimed.(f.flow_fixs := (b,c) :: !(f.flow_fixs));
        ignore (type_valu ctx (bndr_subst b t.elt) c)
      end
  in
  let rec call = function
    | []   -> visit ()
    | a::l ->
       let st = UTimed.Time.save () in
       let (now, failed) = (ref true, ref false) in
       let clash () = if !now then failed := true else visit () in
       Flow_sub.subtype ~clash (flow_ctxt ctx) f.flow_lost a c;
       now := false;
       if !failed then (UTimed.Time.rollback st; call l)
  in
  match types () with
  | []                                                      -> visit ()
  | a::_ when (match a.elt with Univ _ -> true | _ -> false) -> call (types ())
  | _  -> UTimed.(f.flow_todo := (fun () -> call (types ())) :: !(f.flow_todo))

(* Type a term only for the flow graph: [t] is evaluated, but another term equal
   to [t] is used to prove that it has type [c]. *)
and flow_term : ctxt -> term -> prop -> unit = fun ctx t c ->
  let first = ref true in
  let flow_lost () =
    Flow_data.add_lost (Flow.loc t.pos);
    if !first && !Flow.check then
      wrn_msg "flow: part of the flow is unknown at %a" print_wrn_pos t.pos;
    first := false
  in
  let flow_todo = ref [] in
  let ctx = { ctx with flow_only = Some { flow_fixs = ref []; flow_todo; flow_lost
                                          ; flow_first = !(ctx.uvarcount) }
                     ; equations = empty_pool ()
                     ; totality = Effect.create ()
                     ; delim = None
                     ; memo = (empty_memo_tbl (), []) } in
  let st = UTimed.Time.save () in
  let rec run () = match !flow_todo with
    | []   -> ()
    | f::l -> UTimed.(flow_todo := l); f (); run ()
  in
  try ignore (type_term ctx t c); run () with
  | e when is_break e -> raise e
  | _                 -> UTimed.Time.rollback st; flow_lost ()

and type_stac : ctxt -> stac -> prop -> stk_proof = fun ctx s c ->
  log_typ "proving the stack judgment:\n  %a\n  stk ⊢ %a\n  : %a"
    print_pos ctx.positives Print.ex s Print.ex c;
  try
  let r =
    match s.elt with
    (* Higher-order application. *)
    | HApp(_,_,_) ->
        let (_, _, r) = type_stac ctx (Norm.whnf s) c in r
    | SWit(w)   ->
        let (_,a) = !(w.valu) in
        (match ctx.delim with
         | Some i when not (List.memq w i.stacks) -> outside_delim (none (Name(s, none (Valu(none Scis))))) c
         | _                                      -> ());
        Stk_SWit(gen_subtype ctx c a)
    (* Definition. *)
    | HDef(_,d)   ->
        let (_, _, r) = type_stac ctx d.expr_def c in r
    (* Goal *)
    | Goal(_,str,cb) ->
        wrn_msg "goal (stack) %S %a" str print_wrn_pos s.pos;
        Print.pretty ctx.pretty;
        Format.printf "|- %a\n%!" Print.ex c;
        Stk_Goal(str)
    (* Constructors that cannot appear in user-defined stacks. *)
    | Coer(_,_,_) -> .
    | Such(_,_,_) -> .
    | Chck(_,_,_,_)-> .
    | UWit(_)     -> unexpected "∀-witness during typing..."
    | EWit(_)     -> unexpected "∃-witness during typing..."
    | ESch(_)     -> unexpected "schema-witness during typing..."
    | UVar(_)     -> unexpected "unification variable during typing..."
    | Vari(_)     -> unexpected "Free variable during typing..."
    | ITag(_)     -> unexpected "Tag during typing..."
    | FixM(_)     -> invalid_arg "mu in stacks forbidden"
    | FixN(_)     -> invalid_arg "nu in stacks forbidden"
  in (s, c, r)
  with
  | Failed_to_prove _ as e -> raise e
  | e                      -> type_error (E(S,s)) c e

let flow_apply_csts : unit -> unit = fun () ->
  Log.without Flow_sub.apply_csts (flow_ctxt (empty_ctxt ()))

exception Unif_variables

let get_memo name memo =
  let rec fn acc = function
      [] -> (None, Some (List.rev acc))
    | (name',tbl as c)::memo ->
       if name = name' then (Some tbl, Some (List.rev_append acc memo))
       else fn (c::acc) memo
  in
  match memo with
  | None -> (None, None)
  | Some memo -> fn [] memo

let type_check : totality:Effect.t -> val_memo option -> term -> prop
                 -> prop * typ_proof * val_memo =
  fun ~totality memo t a ->
  let st = Timed.Time.save () in
  let st' = UTimed.Time.save () in
  try
    let ctx = { (empty_ctxt ?memo ()) with totality } in
    let prf = type_term ctx t a in
    List.iter (fun f -> f ()) (List.rev !(ctx.add_calls));
    if not (Scp.scp ctx.callgraph) then loops t;
    (* there is no way to parse unif variables in type,
       so [uvars a] hould be empty *)
    assert (uvars a = []);
    reset_tbls ();
    Timed.Time.rollback st;
    (Norm.whnf a, prf, (fst ctx.memo, new_proofs ctx.proofs))
  with e -> reset_tbls (); UTimed.Time.rollback st'; Timed.Time.rollback st; raise e

(* Is it an error because of an effect ? *)
let rec effect_error = function
  | Type_error(_,_,e) | Subtype_error(_,_,_,e) -> effect_error e
  | Illegal_effect _ | Effect_clash _          -> true
  | _                                          -> false

(* The value of a term which is not deterministic would be the one of the proofs, but not
   the one of the program: at toplevel, we can only run it, with the type [{}]. *)
let type_check : val_memo option -> term -> prop -> prop * typ_proof * val_memo =
  fun memo t a ->
  try type_check ~totality:Effect.bot memo t a with e when effect_error e ->
    match (Norm.whnf a).elt with
    | Memb({elt = Valu{elt = Reco(m); _}; _}, _) when A.is_empty m ->
       type_check ~totality:Effect.(known [NonDet]) memo t a
    | _ -> raise e

let use_memo = ref true

let type_check : string -> term -> prop -> memo2 -> prop * typ_proof * memo2 =
  fun name t a (o,n) ->
  let (memo, o) = get_memo name o in
  try
    let (p, prf, memo) = type_check memo t a in
    let n = (name,memo) :: n in
    (p, prf, (o,n))
  with
  | e when chk_exc e && e <> Bad_memo -> raise e
  | e when not (is_break e) && memo <> None ->
     wrn_msg "trying to typecheck without memo (%s)" (Printexc.to_string e);
     let (p, prf, memo) = type_check None t a in
     let n = (name,memo) :: n in
     (p, prf, (o,n))


let type_check name t a m =
  Chrono.add_time type_chrono (type_check name t a) m
