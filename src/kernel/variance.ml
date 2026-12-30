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

(** For the fixpoint [X.f]: is it monotone in [X], and the variances of its parameters, first one first.
    The types may be recursive at the left of an arrow. *)
let rec analyse : type a. (a, a) bndr -> bool * t list = fun f ->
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
  let positive = ref true in
  let variable : type b. t -> b ex loc -> unit = fun v e ->
    if v <> Co && is_x e then positive := false;
    Array.iteri (fun i test -> if test (E e) then add i v) params
  in
  (* nothing is known about what is in a term, a condition or a size *)
  let unknown : type b. b ex loc -> unit = fun e ->
    let iterator : type c. Iter.recall -> c ex loc -> unit = fun {default; _} e -> variable Inv e; default e in
    Iter.(iter { defiterator with iterator; doepsiln = false }) e
  in
  let condition c = match c with
    | Equiv(t,_,u) -> unknown t; unknown u
    | NoBox v      -> unknown v
  in
  let rec fn : type b. t -> b ex loc -> unit = fun v e ->
    let e = Norm.whnf e in
    variable v e;
    match e.elt with
    | Func(_,a,b,_,_)  -> fn (compose Contra v) a; fn v b
    | Prod(m,_)        -> A.iter (fun _ (_,a) -> fn v a) m
    | DSum(m,_)        -> A.iter (fun _ (_,a) -> fn v a) m
    | Univ(_,f)        -> fn v (bndr_term f)
    | Exis(_,f)        -> fn v (bndr_term f)
    | HFun(_,_,f)      -> fn v (bndr_term f)
    | Memb(t,a)        -> unknown t; fn v a
    | Rest(a,c)        -> condition c; fn v a
    | Impl(c,a)        -> condition c; fn v a
    | FixM(_,o,g,l)    -> unknown o; fn_fix v g l
    | FixN(_,o,g,l)    -> unknown o; fn_fix v g l
    | HApp(_,_,_)      ->
       let (E h, args) = spine e in
       if v <> Co && is_x h then positive := false;
       if is_x h then
         List.iteri (fun i (E a) ->
             let w = if i < Array.length params then res.(i) else Some Inv in
             Option.iter (fun w -> fn (compose v w) a) w) args
       else (fn v h; List.iter (fun (E a) -> fn Inv a) args)
    | Arra(_,i,a)      -> fn Inv i; fn v a
    | Vari _           -> ()
    | _                -> unknown e
  (* without monotonicity, a larger body does not give a larger type *)
  and fn_fix : type c d. t -> (c,c) bndr -> (c,d) fix_args -> unit = fun v g l ->
    let (monotone, vs) = analyse g in
    fn (if monotone then v else Inv) (bndr_term g); fn_args v (List.rev vs) l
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
  (!positive, List.map (function None -> Co | Some v -> v) (Array.to_list res))

let monotone : type a. (a, a) bndr -> bool = fun f -> fst (analyse f)
let fix : type a. (a, a) bndr -> t list = fun f -> snd (analyse f)
