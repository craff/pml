(** Variance of the parameters of inductive and coinductive types. *)

open Extra
open Ast
open Pos

type t =
  | Co     (** covariant, or not used *)
  | Contra (** contravariant *)
  | Inv    (** invariant or unknown *)

let compose v w = match (v, w) with
  | (Inv   , _     ) | (_, Inv) -> Inv
  | (Contra, Contra)            -> Co
  | (Co    , w     )            -> w
  | (v     , Co    )            -> v

type any_ex = E : 'a ex loc -> any_ex

(** Head of an higher-order application with its arguments, first one first. *)
let spine : type a. a ex loc -> any_ex * any_ex list = fun e ->
  let rec fn : type a. any_ex list -> a ex loc -> any_ex * any_ex list =
    fun acc e ->
      match (Norm.whnf e).elt with
      | HApp(_,f,a) -> fn (E a :: acc) f
      | _           -> (E e, acc)
  in
  fn [] e

(** Variances of the parameters of the fixpoint [f], first one first. *)
let rec fix : type a. (a, a) bndr -> t list = fun f ->
  let (x, body) = bndr_open f in
  let is_x : type b. b ex loc -> bool = fun e ->
    match (Norm.whnf e).elt with
    | Vari(_,y) -> Bindlib.eq_vars x y
    | _         -> false
  in
  (* tests for the parameters *)
  let rec open_params : type b. (any_ex -> bool) list -> b ex loc
                             -> (any_ex -> bool) list * any_ex = fun acc e ->
    match (Norm.whnf e).elt with
    | HFun(_,_,b) ->
       let (v,e) = bndr_open b in
       let test (E e) = match (Norm.whnf e).elt with
         | Vari(_,y) -> Bindlib.eq_vars v y
         | _         -> false
       in
       open_params (test :: acc) e
    | _           -> (List.rev acc, E e)
  in
  let (params, E body) = open_params [] body in
  let params = Array.of_list params in
  let res = Array.make (Array.length params) None in
  let add i v = match res.(i) with
    | None               -> res.(i) <- Some v
    | Some w when w <> v -> res.(i) <- Some Inv
    | _                  -> ()
  in
  let rec fn : type b. t -> b ex loc -> unit = fun v e ->
    let e = Norm.whnf e in
    Array.iteri (fun i test -> if test (E e) then add i v) params;
    match e.elt with
    | Func(_,a,b,_,_)  -> fn (compose Contra v) a; fn v b
    | Prod(m,_)        -> A.iter (fun _ (_,a) -> fn v a) m
    | DSum(m,_)        -> A.iter (fun _ (_,a) -> fn v a) m
    | Univ(_,f)        -> fn v (bndr_term f)
    | Exis(_,f)        -> fn v (bndr_term f)
    | HFun(_,_,f)      -> fn v (bndr_term f)
    | Memb(_,a)        -> fn v a
    | Rest(a,_)        -> fn v a
    | Impl(_,a)        -> fn v a
    | FixM(_,_,g,l)    -> fn v (bndr_term g); fn_args v (List.rev (fix g)) l
    | FixN(_,_,g,l)    -> fn v (bndr_term g); fn_args v (List.rev (fix g)) l
    | HApp(_,_,_)      ->
       let (E h, args) = spine e in
       if is_x h then
         List.iteri (fun i (E a) ->
             let w = if i < Array.length params then res.(i) else Some Inv in
             Option.iter (fun w -> fn (compose v w) a) w) args
       else (fn v h; List.iter (fun (E a) -> fn Inv a) args)
    | _                -> ()
  (* the last argument comes first *)
  and fn_args : type b c. t -> t list -> (b,c) fix_args -> unit = fun v vs l ->
    match (vs, l) with
    | (_    , Nil     ) -> ()
    | (w::vs, Cns(e,l)) -> fn (compose v w) e; fn_args v vs l
    | ([]   , Cns(e,l)) -> fn Inv e; fn_args v [] l
  in
  (* the recursive calls use the variances that are known: until nothing changes *)
  let rec loop () =
    let old = Array.copy res in
    fn Co body;
    if res <> old then loop ()
  in
  loop ();
  List.map (function None -> Co | Some v -> v) (Array.to_list res)
