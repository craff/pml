(** Evaluation in an abstract machine. *)

open Bindlib
open Pos
open Sorts
open Ast
open Eval

exception Erasure_error of string
let erasure_error : type a. string -> a =
  fun msg -> raise (Erasure_error msg)

let rec valu_erasure : valu -> e_vbox = fun v ->
  let v = Norm.whnf v in
  let pos = v.pos in
  match v.elt with
  | Vari(_,x)   -> box_var (copy_var x mk_vvari (name_of x))
  | HApp(_)     -> erasure_error "not a normalisation value (value)"
  | HDef(_,d)   -> valu_erasure d.expr_def
  | LAbs(_,b,l) -> begin
                     match l with
                     | NoLz ->
                        let f x =
                          let x = copy_var x (mk_free V) (name_of x) in
                          term_erasure (bndr_subst b (mk_free V x))
                        in vlabs (Flow.lam (fst b) pos) (binder_name (snd b)) f
                     | Lazy | Parallel ->
                        vlazy (Flow.lam (fst b) pos) l
                          (term_erasure (bndr_subst b (Reco A.empty)))
                   end
  | Cons(c,v)   -> vcons (Flow.cons pos c.elt) c.elt (valu_erasure v)
  | Reco(m)     -> vreco (if A.length m = 0 then Flow.Non else Flow.reco pos)
                    (A.map (fun (_,v) -> valu_erasure v) m)
  | Scis        -> vscis
  | Numb(k,n)   -> vnumb k n
  | Arry(k,n,l) -> varry k n (List.map valu_erasure l)
  | Goal(_,s,_) -> vscis
  | VDef(d)     -> vvdef d
  | Coer(_,v,_) -> valu_erasure v
  | Chck(_,_,_,v)-> valu_erasure v
  | Such(_,_,r) -> valu_erasure (bseq_open r.binder)
  | VPtr(_)     -> erasure_error "a pool pointer cannot be erased (value)"
  | ITag(_)     -> erasure_error "a tag cannot be erased (value)"
  | VWit(_)     -> erasure_error "a witness cannot be erased (value)"
  | UWit(_)     -> erasure_error "a witness cannot be erased (value)"
  | EWit(_)     -> erasure_error "a witness cannot be erased (value)"
  | ESch(_)     -> erasure_error "a witness cannot be erased (value)"
  | UVar(_)     -> erasure_error "unif. variables cannot be erased (value)"
  | FixM(_)     -> erasure_error "illegal mu (value)"
  | FixN(_)     -> erasure_error "illegal nu (value)"

and     term_erasure : term -> e_tbox = fun t ->
  let t = Norm.whnf t in
  let pos = t.pos in
  match t.elt with
  | Vari(_,x)   -> box_var (copy_var x mk_tvari (name_of x))
  | HApp(_)     -> erasure_error "not a normalisation value (term)"
  | HDef(_,d)   -> term_erasure d.expr_def
  | Valu(v)     -> tvalu (valu_erasure v)
  | Appl(t,u,l) -> let k = Flow.app pos (fun_name t) in
                   begin
                     match l with
                     | Lazy | Parallel -> tfrce k (term_erasure t)
                     | NoLz ->
                        match t.elt, u.elt with
                        | Valu{elt= LAbs(_,b,_)}, Hint({elt = Sugar;_},_)
                             when binder_constant (snd b) ->
                           term_erasure (bndr_subst b (unbox unit_reco).elt)
                        | _ ->  tappl k (term_erasure t) (term_erasure u)
                   end
  | FixY(b)     -> let f x =
                     let x = copy_var x (mk_free T) (name_of x) in
                     valu_erasure (bndr_subst b (mk_free T x))
                   in tfixy (binder_name (snd b)) f
  | MAbs(b)     -> let f x =
                     let x = copy_var x (mk_free S) (name_of x) in
                     term_erasure (bndr_subst b (mk_free S x))
                   in tmabs (binder_name (snd b)) f
  | Name(s,t)   -> tname (stac_erasure s) (term_erasure t)
  | Proj(v,l)   -> tproj (Flow.proj pos l.elt) (valu_erasure v) l.elt
  | Case(v,m)   -> let f (_,b) =
                     let f x =
                       let x = copy_var x (mk_free V) (name_of x) in
                       term_erasure (bndr_subst b (mk_free V x))
                     in (binder_name (snd b), f)
                   in tcase (Flow.case pos) (valu_erasure v) (A.map f m)
  | Prnt(s)     -> tprnt s
  | Repl(t,_)   -> term_erasure t
  | Delm(t)     -> tdelm (term_erasure t)
  | Hint(h,t)   -> begin
                     match h.elt with Sugar -> tvalu (vreco Flow.Non A.empty)
                                    | _ -> term_erasure t
                   end
  | Clck(v)     -> tclck (valu_erasure v)
  | Oper(k,o,l) -> toper k o (List.map valu_erasure l) (Flow.loc pos)
  | Coer(_,t,_) -> term_erasure t
  | Chck(_,_,_,t)-> term_erasure t
  | Such(_,_,r) -> term_erasure (bseq_open r.binder)
  | TPtr(_)     -> erasure_error "a pool pointer cannot be erased (term)"
  | ITag(_)     -> erasure_error "a tag cannot be erased (term)"
  | UWit(_)     -> erasure_error "a witness cannot be erased (term)"
  | EWit(_)     -> erasure_error "a witness cannot be erased (term)"
  | ESch(_)     -> erasure_error "a witness cannot be erased (term)"
  | UVar(_)     -> erasure_error "unif. variables cannot be erased (term)"
  | Goal(_)     -> erasure_error "a goal cannot be erased (term)"
  | FixM(_)     -> erasure_error "illegal mu (term)"
  | FixN(_)     -> erasure_error "illegal nu (term)"

and     stac_erasure : stac -> e_sbox = fun s ->
  let s = Norm.whnf s in
  match s.elt with
  | Vari(_,x) -> box_var (copy_var x mk_svari (name_of x))
  | HApp(_)   -> erasure_error "not a normalisation value (stack)"
  | HDef(_,d) -> stac_erasure d.expr_def
  | Goal(_)   -> sepsi
  | ITag(_)   -> erasure_error "a tag cannot be erased (stack)"
  | SWit(_)   -> erasure_error "a witness cannot be erased (stack)"
  | UWit(_)   -> erasure_error "a witness cannot be erased (stack)"
  | EWit(_)   -> erasure_error "a witness cannot be erased (stack)"
  | ESch(_)   -> erasure_error "a witness cannot be erased (stack)"
  | UVar(_)   -> erasure_error "unif. variables cannot be erased (stack)"
  | FixM(_)   -> erasure_error "illegal mu (stack)"
  | FixN(_)   -> erasure_error "illegal nu (stack)"
  | Coer(_)   -> .
  | Such(_)   -> .
  | Chck(_)   -> .


let valu_erasure : valu -> e_valu =
  fun v -> unbox (valu_erasure v)

let term_erasure : term -> e_term =
  fun t -> unbox (term_erasure t)

let stac_erasure : stac -> e_stac =
  fun s -> unbox (stac_erasure s)

(* Conversion of erased expression to expression. *)

(** Evaluation in an abstract machine. *)
(** An evaluated value may contain the same value many times: it is only translated once. *)
module Memo = Hashtbl.Make(struct type t = e_valu let equal = (==) let hash = Hashtbl.hash end)

let rec to_valu : vbox Memo.t -> e_valu -> vbox = fun memo v ->
  let to_valu = to_valu memo and to_term = to_term memo in
  let shared f = try Memo.find memo v with Not_found -> let r = f () in Memo.add memo v r; r in
  match v with
  | VVari(x)   -> vari no_pos (copy_var x (mk_free V) (name_of x))
  | VLAbs(_,b) -> shared @@ fun () ->
                  let f x =
                    let x = copy_var x mk_vvari (name_of x) in
                    to_term (subst b (mk_vvari x))
                  in labs no_pos NoLz None (Pos.none (binder_name b)) f
  | VLazy(_,l,e) -> begin
                    match !e with
                    | Frz t -> labs no_pos l None
                                 (Pos.none "_") (fun _ -> to_term t)
                    | Val v -> to_valu v
                  end
  | VCons(_,c,v) -> cons no_pos (Pos.none c) (to_valu v)
  | VReco(_,m)   -> shared @@ fun () -> reco no_pos (A.map (fun v -> (no_pos, to_valu v)) m)
  | VVdef(d)   -> box (Pos.none (VDef d))
  | VScis      -> scis no_pos
  | VNumb(k,n) -> numb no_pos k n
  | VArry(k,n,t) -> arry no_pos k n (List.map to_valu (Array.to_list t))

and to_term : vbox Memo.t -> e_term -> tbox = fun memo t ->
  let to_valu = to_valu memo and to_term = to_term memo and to_stac = to_stac memo in
  match t with
  | TVari(a)   -> vari no_pos (copy_var a (mk_free T) (name_of a))
  | TValu(v)   -> valu no_pos (to_valu v)
  | TAppl(_,t,u) -> appl no_pos NoLz (to_term t) (to_term u)
  | TFrce(_,t)   -> appl no_pos Lazy (to_term t)
                    (to_term (TValu (VReco(Flow.Non,A.empty))))
  | TDelm(t)   -> to_term t
  | TFixY(b)   -> let f x =
                    let x = copy_var x mk_tvari (name_of x) in
                    to_valu (subst b (mk_tvari x))
                  in
                  fixy no_pos (Pos.none (binder_name b)) f
  | TMAbs(b)   -> let f x =
                    let x = copy_var x mk_svari (name_of x) in
                    to_term (subst b (mk_svari x))
                  in mabs no_pos (Pos.none (binder_name b)) f
  | TName(s,t) -> to_stac s (to_term t)
  | TProj(_,v,l) -> proj no_pos (to_valu v) (Pos.none l)
  | TCase(_,v,m) -> let f b =
                    let f x =
                      let x = copy_var x mk_vvari (name_of x) in
                      to_term (subst b (mk_vvari x))
                    in (no_pos, Pos.none (binder_name b), f)
                  in case no_pos (to_valu v) (A.map f m)
  | TPrnt(s)   -> prnt no_pos s
  | TClck(v)   -> clck no_pos (to_valu v)
  | TOper(k,o,l,_) -> oper no_pos k o (List.map to_valu l)

and to_stac : vbox Memo.t -> e_stac -> tbox -> tbox = fun memo s t ->
  let to_valu = to_valu memo and to_term = to_term memo in
  let rec fn s t =
    match s with
    | SVari(a)   -> name no_pos (vari no_pos
                       (copy_var a (mk_free S) (name_of a))) t
    | SEpsi      -> t
    | SPush(_,v,s) -> fn s (appl no_pos NoLz t (valu no_pos (to_valu v)))
    | SFram(_,u,s) -> fn s (appl no_pos NoLz (to_term u) t)
  in fn s t

(** The functions in the result may keep the table, which would be written in the compiled files. *)
let with_memo f = let memo = Memo.create 101 in let r = unbox (f memo) in Memo.reset memo; r

let to_valu : e_valu -> valu =
  fun v -> with_memo (fun memo -> to_valu memo v)

let to_term : e_term -> term =
  fun t -> with_memo (fun memo -> to_term memo t)
