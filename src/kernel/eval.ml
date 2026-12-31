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

let varry : Prim.kind -> int64 -> e_vbox list -> e_vbox =
  fun k n l -> box_apply (fun l -> VArry(k, n, Array.of_list l)) (box_list l)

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
  | VVari(_) | VScis | VNumb _ | VArry _ -> Flow.Non

(* Machine integer. *)
let rec to_numb v = match v with
  | VNumb(_,n) -> n
  | VVdef(d)   -> to_numb (Lazy.force d.value_eval)
  | _          -> runtime_error "not a machine integer"

(** The evaluation can not call this function of C. *)
exception C_function of string

(* Operation on machine integers. *)
let compute k o l p =
  let rec unary n acc = if n = 0L then acc else unary (Int64.pred n) (succ acc) in
  (match o with Prim.Extern e -> raise (C_function e.code) | _ -> ());
  match (o, List.map to_numb l) with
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
  | (TOper(k,Prim.Array o,l,p), pi  ) -> eval (TValu(array k o l p)) pi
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

(* Operation on arrays. The functions are applied to the indexes in increasing order. *)
and array k o l p =
  let rec to_array v = match v with
    | VArry(k,n,t) -> (k, n, t)
    | VVdef(d)     -> to_array (Lazy.force d.value_eval)
    | _            -> runtime_error "not an array"
  in
  let size i j =
    let n = Prim.size k i j in
    if Int64.unsigned_compare n (Int64.of_int Sys.max_array_length) > 0
       || (n = 0L && Prim.compare_numb k i j <= 0) then
      runtime_error "array too large";
    Int64.to_int n
  in
  let inside n t i =
    Int64.unsigned_compare (Int64.sub i n) (Int64.of_int (Array.length t)) < 0 in
  let index n t i =
    if not (inside n t i) then runtime_error "index out of bounds";
    Int64.to_int (Int64.sub i n)
  in
  (* the bounds of an empty array are 1 and 0 *)
  let make i t = VArry(k, (if t = [||] then 1L else i), t) in
  let numb k n = VNumb(k, Prim.wrap k n) in
  let apply f v = eval (TAppl(Flow.App(p,"array"), TValu f, TValu v)) SEpsi in
  match (o, l) with
  | (Prim.Make, [i;j;v]) ->
     let (i,j) = (to_numb i, to_numb j) in make i (Array.make (size i j) v)
  | (Prim.New, [t;i;j])  ->
     let _ = to_array t in
     let (i,j) = (to_numb i, to_numb j) in make i (Array.make (size i j) VScis)
  | (Prim.Init, [i;j;f]) ->
     let (i,j) = (to_numb i, to_numb j) in
     let fn n = apply f (numb k (Int64.add i (Int64.of_int n))) in
     make i (Array.init (size i j) fn)
  | (Prim.Min, [t])      -> let (k, n, _) = to_array t in numb k n
  | (Prim.Max, [t])      ->
     let (k, n, t) = to_array t in numb k (Int64.add n (Int64.of_int (Array.length t - 1)))
  | (Prim.In, [t;i])     ->
     let (_, n, t) = to_array t in
     let c = if inside n t (to_numb i) then "true" else "false" in
     VCons(Flow.Con(p,c), c, VReco(Flow.Non, A.empty))
  | (Prim.Get, [t;i]) -> let (_, n, t) = to_array t in t.(index n t (to_numb i))
  | (Prim.(Set | Set_part), [t;i;v]) ->
     let (k, n, t) = to_array t in
     let t = Array.copy t in t.(index n t (to_numb i)) <- v; VArry(k, n, t)
  | (Prim.(Left | Right), [t;m]) ->
     let (k, n, t) = to_array t in
     let make i t = VArry(k, (if t = [||] then 1L else i), t) in
     let m = to_numb m and nb = Array.length t in
     let c = if Prim.compare_numb k m n <= 0 then 0 else
               let c = Int64.sub m n in
               if Int64.unsigned_compare c (Int64.of_int nb) > 0 then nb else Int64.to_int c in
     if o = Prim.Left then make n (Array.sub t 0 c)
     else make (Int64.add n (Int64.of_int c)) (Array.sub t c (nb - c))
  | (Prim.Join, [t;u;_;_;_]) ->
     let (k, n, t) = to_array t and (_, m, u) = to_array u in
     VArry(k, (if t = [||] then m else n), Array.append t u)
  | (Prim.Meets, [t;u])  ->
     let (k, n, t) = to_array t and (_, m, _) = to_array u in
     let last = Prim.wrap k (Int64.add n (Int64.of_int (Array.length t - 1))) in
     let c = if Prim.compare_numb k last m < 0 && Int64.succ last = m then "true" else "false" in
     VCons(Flow.Con(p,c), c, VReco(Flow.Non, A.empty))
  | (Prim.Whole, [t;_;_]) -> t
  | (Prim.Map, [f;t])    -> let (k, n, t) = to_array t in VArry(k, n, Array.map (apply f) t)
  | _                    -> runtime_error "invalid operation"


let evalu_chrono = Chrono.create "evalu"

let eval : e_term -> e_valu = fun t ->
  Chrono.add_time evalu_chrono (eval t) SEpsi
