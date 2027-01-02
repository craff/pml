(** Evaluation in an abstract machine. *)

open Bindlib
open Ast

module A = Assoc

type e_vvar = e_valu Bindlib.var
type e_tvar = e_term Bindlib.var
type e_svar = e_stac Bindlib.var

type e_vbox = e_valu Bindlib.box
type e_tbox = e_term Bindlib.box
type e_sbox = e_stac Bindlib.box

let mk_vvari : e_valu Bindlib.var -> e_valu =
  fun x -> VVari(x)

let mk_tvari : e_term Bindlib.var -> e_term =
  fun x -> TVari(x)

let mk_svari : e_stac Bindlib.var -> e_stac =
  fun x -> SVari(x)

(* Smart constructors for values. *)
let vlabs : Flow.t -> string -> (e_vvar -> e_tbox) -> e_vbox =
  fun k x f ->
    box_apply
      (fun b -> VLAbs(k,b))
      (let v = new_var mk_vvari x in bind_var v (f v))

let vlazy : Flow.t -> laz -> e_tbox -> e_vbox =
  fun k l -> box_apply (fun t -> VLazy(k, l, ref (Frz t)))

let vcons : Flow.t -> string -> e_vbox -> e_vbox =
  fun k c -> box_apply (fun v -> VCons(k,c,v))

let vreco : Flow.t -> e_vbox A.t -> e_vbox =
  fun k m -> box_apply (fun m -> VReco(k,m)) (A.lift_box m)

let vscis : e_vbox =
  box VScis

let vnumb : Prim.kind -> int64 -> e_vbox =
  fun k n -> box (VNumb(k,n))

let vvdef : value -> e_vbox =
  fun v -> box (VVdef v)

(* Smart constructors for terms. *)
let tvalu : e_vbox -> e_tbox =
  box_apply (fun v -> TValu(v))

let tappl : Flow.t -> e_tbox -> e_tbox -> e_tbox =
  fun k -> box_apply2 (fun t u -> TAppl(k,t,u))

let tfrce : Flow.t -> e_tbox -> e_tbox =
  fun k -> box_apply (fun t -> TFrce(k,t))

let tdelm : e_tbox -> e_tbox =
  box_apply (fun t -> TDelm t)

let tfixy : string -> (e_tvar -> e_vbox) -> e_tbox =
  fun x f -> box_apply (fun b -> TFixY(b))
                       (let v = new_var mk_tvari x in
                        bind_var v (f v))

let tmabs : string -> (e_svar -> e_tbox) -> e_tbox =
  fun x f -> box_apply (fun b -> TMAbs(b))
                       (let v = new_var mk_svari x in
                        bind_var v (f v))

let tname : e_sbox -> e_tbox -> e_tbox =
  box_apply2 (fun s t -> TName(s,t))

let tproj : Flow.t -> e_vbox -> string -> e_tbox =
  fun k v l -> box_apply (fun v -> TProj(k,v,l)) v

let tcase : Flow.t -> e_vbox -> (string * (e_vvar -> e_tbox)) A.t -> e_tbox =
  fun k v m ->
    let f (x,f) =
      let v = new_var mk_vvari x in
      bind_var v (f v)
    in
    box_apply2 (fun v m -> TCase(k,v,m)) v (A.map_box f m)

let tprnt : string -> e_tbox =
  fun s -> box (TPrnt(s))

let tclck : e_vbox -> e_tbox =
  fun v -> box_apply (fun v -> TClck v) v

let toper : Prim.kind -> Prim.op -> e_vbox list -> Flow.loc -> e_tbox =
  fun k o l p -> box_apply (fun l -> TOper(k,o,l,p)) (box_list l)

(* Smart constructors for stacks. *)
let sepsi : e_sbox =
  box SEpsi

let spush : Flow.t -> e_vbox -> e_sbox -> e_sbox =
  fun k -> box_apply2 (fun v s -> SPush(k,v,s))

let sfram : Flow.t -> e_tbox -> e_sbox -> e_sbox =
  fun k -> box_apply2 (fun t s -> SFram(k,t,s))

(* Reduction. *)
type proc = e_term * e_stac

exception Runtime_error of string
let runtime_error : type a. string -> a =
  fun msg -> raise (Runtime_error msg)


(* Numbers of the clock. *)
let zero = VCons(Flow.clock "Zero", "Zero", VReco(Flow.Non, A.empty))
let succ n = VCons(Flow.clock "S", "S", n)

(* [clock_reads] is the next number: it changes when the clock is read. *)
let (read_clock, clock_reads) =
  let clock = ref zero in
  ((fun () ->
    let r = !clock in
    clock := succ r;
    r), (fun () -> !clock))

(* The node of the construction of a value. *)
let rec node : e_valu -> Flow.t = function
  | VLAbs(k,_) | VLazy(k,_,_) | VCons(k,_,_) | VReco(k,_) -> k
  | VVdef(d)           -> node (Lazy.force d.value_eval)
  | VVari(_) | VScis | VNumb _ -> Flow.Non

(* Operation on machine integers. *)
let compute k o l p =
  let rec numb v = match v with
    | VNumb(_,n) -> n
    | VVdef(d) -> numb (Lazy.force d.value_eval)
    | _        -> runtime_error "not a machine integer"
  in
  let rec unary n acc = if n = 0L then acc else unary (Int64.pred n) (succ acc) in
  match (o, List.map numb l) with
  | (Prim.To_nat, [n]) -> unary n zero
  | (_          , l  ) ->
     match Prim.eval k o l with
     | Some (Numb n) -> VNumb(Prim.result k o, n)
     | Some (Bool b) ->
        let c = if b then "true" else "false" in
        VCons(Flow.Con(p,c), c, VReco(Flow.Non, A.empty))
     | None          -> runtime_error "invalid operation"

let rec eval : e_term -> e_stac -> e_valu = fun t s -> match (t, s) with
  | (TValu(v)          , SEpsi      ) -> v
  | (TValu(v)          , SFram(k,t,pi)) -> eval t (SPush(k,v,pi))
  | (TValu(VVdef(d))   , pi         ) -> eval (TValu(Lazy.force d.value_eval)) pi
  | (TValu(VLAbs(f,b)) , SPush(k,v,pi)) ->
     Flow.use f k; Flow.use (node v) (Flow.var f ""); eval (subst b v) pi
  | (TClck(_)          , pi         ) -> eval (TValu(read_clock ())) pi
  | (TValu(VLazy(f,_,e)) , SPush(k,_,pi)) ->
     Flow.use f k;
     let v =
       match !e with
       | Frz t -> let v = eval t SEpsi in e := Val v; v
       | Val v -> v
     in
     eval (TValu v) pi
  | (TAppl(k,t,u)      , pi         ) -> eval u (SFram(k,t,pi))
  | (TDelm(t)          , pi         ) -> eval t pi
  | (TFrce(k,t)        , pi         ) -> eval t (SPush(k,VReco(Flow.Non,A.empty),pi))
  | (TFixY(b) as t     , pi         ) -> eval (TValu(subst b t)) pi
  | (TMAbs(b)          , pi         ) -> eval (subst b pi) pi
  | (TName(pi,t)       , _          ) -> eval t pi
  | (TProj(k,VVdef(d),l), pi        ) -> eval (TProj(k,Lazy.force d.value_eval,l)) pi
  | (TProj(k,VReco(f,m),l), pi      ) ->
       Flow.use f k;
       begin
        match A.find l m with
        | v                   -> Flow.find f l (node v); eval (TValu v) pi
        | exception Not_found -> runtime_error "Unknown record field"
      end
  | (TCase(k,VVdef(d),m), pi        ) -> eval (TCase(k,Lazy.force d.value_eval,m)) pi
  | (TCase(k,VCons(f,c,v),m), pi    ) ->
      Flow.use f k; Flow.use (node v) (Flow.var k c); Flow.find f c (node v);
      begin
        match A.find c m with
        | b                   -> eval (subst b v) pi
        | exception Not_found -> runtime_error "Unknown constructor"
      end
  | (TOper(k,o,l,p)    , pi         ) -> eval (TValu(compute k o l p)) pi
  | (TPrnt(s)          , pi         ) ->
     begin
       let open Output in
       if !verbose > Silent then Printf.printf "%s%!" s;
       eval (TValu(VReco(Flow.Non,A.empty))) pi
     end
  (* Runtime errors. *)
  | (TProj(_)          , _          ) -> runtime_error "invalid projection"
  | (TCase(_)          , _          ) -> runtime_error "invalid case analysis"
  | (TVari(_)          , _          ) -> runtime_error "free term variable"
  | (TValu(_)          , _          ) -> runtime_error "free stack variable"

let evalu_chrono = Chrono.create "evalu"

let eval : e_term -> e_valu = fun t ->
  Chrono.add_time evalu_chrono (eval t) SEpsi
