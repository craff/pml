(** The pool: a graph storing all the known terms and their equalities. This file
    contains its type and the functions reading or updating a single node. The
    decision procedure is in [Equiv] and the printing in [Pool_print]. *)

open Extra
open Bindlib
open Ptr
open Sorts
open Ast
open Pos
open Hash
open Compare

(** Managment of closures, a closure is a binder with all closed subterms
    taken outside. They are necessary because expressions like add e1 e2 are
    reduced to a case analysis and e1 and e2 are then moved under a case. But
    one needs to know that e1 = f1 implies add e1 e2 = add f1 e2.  *)

(** funptr are normal closures used by bndr, it is a binder waiting for
    the arrays of values and terms that were taken outside to give back the
    initial binder *)
type ('a, 'b) funptr = (v ex, (t ex, ('a, 'b) bndr) mbinder) mbinder

(** funptr are then hashconsed *)
let hash_funptr : type a b.a sort -> (a, b) funptr -> int =
  fun s b ->
    let c = ref (-1) in
    let new_itag : type a. a sort -> a ex =
      fun s -> incr c; ITag(s,!c)
    in
    let a = mbinder_arity b in
    let vs = Array.init a (fun _ -> new_itag V) in
    let b = msubst b vs in
    let a = mbinder_arity b in
    let ts = Array.init a (fun _ -> new_itag T) in
    let b = msubst b ts in
    hash_bndr s b

let eq_funptr : type a b.a sort -> (a, b) funptr -> (a, b) funptr -> bool =
  fun s b1 b2 -> eq_mbinder (eq_mbinder (eq_bndr s)) b1 b2

type anyfunptr = T : 'a sort * 'b sort * ('a, 'b) funptr -> anyfunptr
module Fun =
  struct
    type t = anyfunptr

    let equal (T (sa1,sr1,f1)) (T (sa2,sr2,f2)) =
      match eq_sort sa1 sa2 with
      | Eq.Eq ->
         begin
           match eq_sort sr1 sr2 with
           | Eq.Eq -> eq_funptr sa1 f1 f2
           | _ -> false
         end
      | _ -> false

    let hash (T (sa,sr,f)) =
      Hashtbl.hash (hash_sort sa, hash_sort sr, hash_funptr sa f)
  end
module FunHash = Hashtbl.Make(Fun)

(** This is the main type of a binder closure *)
type ('a,'b) bndr_closure = ('a, 'b) funptr * VPtr.t array * Ptr.t array

(** this second type of closure is used for higher order term in the pool.
    It is rather similar to the previous one *)
type 'a clsptr = (v ex, (t ex, 'a ex loc) mbinder) mbinder

let hash_clsptr : type a. a clsptr -> int =
  fun b ->
    let c = ref (-1) in
    let new_itag : type a. a sort -> a ex =
      fun s -> incr c; ITag(s,!c)
    in
    let a = mbinder_arity b in
    let vs = Array.init a (fun _ -> new_itag V) in
    let b = msubst b vs in
    let a = mbinder_arity b in
    let vs = Array.init a (fun _ -> new_itag T) in
    let b = msubst b vs in
    hash_expr b

let eq_clsptr : type a. a clsptr -> a clsptr -> bool =
  fun b1 b2 -> eq_mbinder (eq_mbinder eq_expr) b1 b2

type anyclsptr = C : 'a sort * 'a clsptr -> anyclsptr
module Cls =
  struct
    type t = anyclsptr

    let equal (C (sa1,f1)) (C (sa2,f2)) =
      match eq_sort sa1 sa2 with
      | Eq.Eq -> eq_clsptr f1 f2
      | _ -> false

    let hash (C (sa,f)) =
      Hashtbl.hash (hash_sort sa, hash_clsptr f)
  end
module ClsHash = Hashtbl.Make(Cls)

type 'a closure = 'a clsptr * VPtr.t array * Ptr.t array

(** Closure substitution *)
let subst_closure (funptr,vs,ts) =
  let vs = Array.map (fun v -> VPtr v) vs in
  let ts = Array.map (fun t -> TPtr t) ts in
  msubst (msubst funptr vs) ts

(** Wrapper for higher-order application. *)
type _ ho_appl =
  | HO : 'a sort * ('a -> 'b) closure * 'a closure -> 'b ho_appl

(** Type of a value node. *)
type v_node =
  | VN_LAbs of (v, t) bndr_closure * laz
  | VN_Cons of A.key loc * VPtr.t
  | VN_Reco of VPtr.t A.t
  | VN_Defi of value   (* closed definition *)
  | VN_Scis
  | VN_Numb of Prim.kind * int64
  | VN_Arry of Prim.kind * int64 * VPtr.t list
  | VN_VWit of (vwit, string) eps
  | VN_UWit of (v qwit, string) eps
  | VN_EWit of (v qwit, string) eps
  | VN_ESch of int * seps
  | VN_HApp of v ho_appl
  | VN_UVar of v uvar
  | VN_Vari of v var
  | VN_Goal of v ex loc

(** Type of a term node. *)
type t_node =
  | TN_Valu of VPtr.t
  | TN_Appl of Ptr.t * Ptr.t * laz
  | TN_MAbs of (s,t) bndr_closure
  | TN_Name of s ex loc * Ptr.t
  | TN_Proj of VPtr.t * A.key loc
  | TN_Case of VPtr.t * (v,t) bndr_closure A.t
  | TN_Delm of Ptr.t
  | TN_FixY of (t,v) bndr_closure * tn_fixy_state Timed.tref
  | TN_Prnt of string
  | TN_UWit of (t qwit, string) eps
  | TN_EWit of (t qwit, string) eps
  | TN_ESch of int * seps
  | TN_HApp of t ho_appl
  | TN_UVar of t uvar
  | TN_Vari of t var
  | TN_Goal of t ex loc
  | TN_Clck of VPtr.t
  | TN_Oper of Prim.kind * Prim.op * VPtr.t list

 and tn_fixy_state =
   | Prep
   | Init of Ptr.t

type _ ty += T_Node : t_node ty
           | V_Node : v_node ty

(** Type of a pool. *)
type pool =
  { vs       : (VPtr.t * v_node) list
  ; ts       : (TPtr.t * t_node) list
  ; os       : (Ptr.t * t ex loc) list
  ; next     : int    (** counter to generate new nodes *)
  ; time     : Timed.Time.t (** Current time for references *)
  ; id       : int (** Identifies the pool in the terms, see [get_usr] *)
  ; ineq     : (ptr * ptr) list
  ; eq_map   : (ptr * ptr) list (* just for printing and debugging *)
  ; values   : (value * v_ptr) list
  ; v_defs   : (v expr * v_ptr) list
  ; e_defs   : (t expr * Ptr.t) list
  ; in_uni   : (Ptr.t * Ptr.t) list(* to avoid loop un unif_ptr, see note *)
  }

let save_time po =
  (* saving time requires rolling back in the pool, otherwise
     we may restore a time in another branch of the proof *)
  Timed.Time.rollback po.time;
  UTimed.Time.save ()

(**
   Here are some invariants of the pool:

   1°) every Ptr.t is present in the map vs if it is a VPtr.t
       and ts if it is a TPtr.t

   2°) Parents of a node are only significative and searched for
       nodes that have no link in the union-find map (i.e.,
       parents are unused if the node is present in the eq_map).

   3°) Term in the pool are kept in normal form. Any update that
       could trigger other normalisation has to be propagated.
       This is the role of the parent node.

       TODO #4: manage update of unification variables
 *)

let funptrs : anyfunptr FunHash.t = FunHash.create 256
let clsptrs : anyclsptr ClsHash.t = ClsHash.create 256

let reset_tbls () =
  Epsilon.reset_epsilons ();
  ClsHash.clear clsptrs;
  FunHash.clear funptrs

(** Find operation (with path contraction). *)
let find : Ptr.t -> pool -> Ptr.t = fun p po ->
  let rec follow p time =
    try
      let q = ptr_get p time in
      follow q time
    with Not_found -> p
  in
  follow p po.time

let find_valu : VPtr.t -> pool -> VPtr.t = fun p po ->
  let p = find (Ptr.V_ptr p) po in
  match p with
  | Ptr.V_ptr p -> p
  | Ptr.T_ptr _ -> assert false

(** Initial, empty pool. *)
let empty_pool : unit -> pool =
  let count = ref 0 in fun () -> incr count;
  { vs     = []
  ; ts     = []
  ; os     = []
  ; next   = 0
  ; time   = Timed.Time.save ()
  ; id     = !count
  ; ineq   = []
  ; eq_map = []
  ; values = []
  ; v_defs = []
  ; e_defs = []
  ; in_uni = []
  }

(** The field [usr] of a term contains the pointer of this term in the pool, to
    avoid searching it again. This pointer has no meaning in another pool: when
    auto builds a new pool, it would find there the pointers of the old one, as
    if the terms were already inserted. Hence the pointer is stored with the
    identifier of its pool.

    [get_usr r po] returns [Nothing] if the term was not inserted in [po] or if
    it was inserted in another pool since. In the last case, the term is just
    inserted again and the same node is found. *)
type Pos.user += In_pool of int * Pos.user

let get_usr : Pos.user Timed.tref -> pool -> Pos.user = fun r po ->
  match Timed.get po.time r with
  | In_pool(id,u) when id = po.id -> u
  | _                             -> Pos.Nothing

let set_usr : Pos.user Timed.tref -> Pos.user -> pool -> Timed.Time.t =
  fun r u po -> Timed.set po.time r (In_pool(po.id,u))

(** Node search. *)
let find_v_node : VPtr.t -> pool -> v_node = fun p po ->
  let open Ptr in
  match p.vval with
  | DP(V_Node, v) -> v
  | _ -> assert false

let find_t_node : TPtr.t -> pool -> t_node = fun p po ->
  let open Ptr in
  match p.tval with
  | DP(T_Node, v) -> v
  | _ -> assert false

(** Managment of the boolean fields in the various nodes *)
let get_bs : VPtr.t -> pool -> bool = fun p po ->
  let open Ptr in
  Timed.get po.time p.bs

let set_bs : VPtr.t -> pool -> pool = fun p po ->
  let open Ptr in
  { po with time = Timed.set po.time p.bs true }

let get_ns : TPtr.t -> pool -> bool = fun p po ->
  let open Ptr in
  Timed.get po.time p.ns

let set_ns : TPtr.t -> pool -> pool = fun p po ->
  let open Ptr in
  { po with time = Timed.set po.time p.ns true }

let get_fs : TPtr.t -> pool -> bool = fun p po ->
  let open Ptr in
  Timed.get po.time p.fs

let set_fs : TPtr.t -> pool -> pool = fun p po ->
  let open Ptr in
  { po with time = Timed.set po.time p.fs true }

let push_uni : Ptr.t -> Ptr.t -> pool -> pool = fun p1 p2 po ->
  { po with in_uni = (p1, p2) :: po.in_uni }

let test_uni : Ptr.t -> Ptr.t -> pool -> bool = fun p1 p2 po ->
  List.exists (fun (q1,q2) -> eq_ptr p1 q1 && eq_ptr p2 q2) po.in_uni

let pop_uni : Ptr.t -> Ptr.t -> pool -> pool = fun p1 p2 po ->
  match po.in_uni with
  | [] -> assert false
  | (q1, q2) :: in_uni ->
     assert (eq_ptr p1 q1);
     assert (eq_ptr p2 q2);
     { po with in_uni }

(** Geting the children sons of a node. *)

let children_bndr_closure
    : type a b. (a, b) bndr_closure -> (int -> par_key) ->
           int * (par_key * Ptr.t) list -> int * (par_key * Ptr.t) list
  = fun (_,vs,ts) fn (i0, acc) ->
    let res = ref acc in
    Array.iteri (fun i vptr -> res := (fn (i+i0), Ptr.V_ptr vptr) :: !res) vs;
    let i0 = i0 + Array.length vs in
    Array.iteri (fun i ptr -> res := (fn (i+i0), ptr) :: !res) ts;
    let i0 = i0 + Array.length ts in
    (i0, !res)

let children_closure
    : type a. a closure -> (int -> par_key) ->
           int * (par_key * Ptr.t) list -> int * (par_key * Ptr.t) list
  = fun (_,vs,ts) fn (i0, acc) ->
    let res = ref acc in
    Array.iteri (fun i vptr -> res := (fn (i+i0), Ptr.V_ptr vptr) :: !res) vs;
    let i0 = i0 + Array.length vs in
    Array.iteri (fun i ptr -> res := (fn (i+i0), ptr) :: !res) ts;
    let i0 = i0 + Array.length ts in
    (i0, !res)

let children_v_node : v_node -> (par_key * Ptr.t) list = fun n ->
  match n with
  | VN_HApp c     -> let HO(_,b,c) = c in
                     let kn n = KV_HApp n in
                     snd (children_closure b kn
                         (children_closure c kn (0, [])))
  | VN_LAbs(b,_)  -> let kn n = KV_LAbs n in
                     snd (children_bndr_closure b kn (0, []))
  | VN_Cons(a,pv) -> [(KV_Cons a.elt, Ptr.V_ptr pv)]
  | VN_Reco(m)    -> A.fold (fun a p s -> ((KV_Reco a, Ptr.V_ptr p)::s)) m []
  | VN_Defi _
  | VN_VWit _
  | VN_UWit _
  | VN_EWit _
  | VN_ESch _
  | VN_Goal _
  | VN_UVar _ (* TODO #4 check *)
  | VN_Vari _
  | VN_Scis       -> []
  | VN_Numb _     -> []
  | VN_Arry(_,_,l)-> List.mapi (fun i p -> (KV_Arry i, Ptr.V_ptr p)) l

let children_t_node : t_node -> (par_key * Ptr.t) list = fun n ->
  match n with
  | TN_Valu(pv)    -> [(KT_Valu, Ptr.V_ptr pv)]
  | TN_Appl(pt,pu,_) -> [(KT_Appl `Right, pu); (KT_Appl `Left, pt)]
  | TN_Name(_,pt)  -> [(KT_Name, pt)]
  | TN_Proj(pv,l)  -> [(KT_Proj l.elt, Ptr.V_ptr pv)]
  | TN_Case(pv,cs) -> (KT_Case None, Ptr.V_ptr pv) ::
                        A.fold (fun a b acc ->
                            let kn n = KT_Case (Some (a, n)) in
                            snd (children_bndr_closure b kn (0,acc)))
                          cs []
  | TN_Delm(pt)    -> [(KT_Delm, pt)]
  | TN_FixY(b,_)   -> let kn n = KT_FixY n in
                      snd (children_bndr_closure b kn (0, []))
  | TN_MAbs b      -> let kn n = KT_MAbs n in
                      snd (children_bndr_closure b kn (0, []))
  | TN_HApp c      -> let HO(_,b,c) = c in
                      let kn n = KT_HApp n in
                      snd (children_closure b kn
                          (children_closure c kn (0,[])))
  | TN_Clck(pv)    -> [(KT_Clck, Ptr.V_ptr pv)]
  | TN_Oper(k,o,l) -> List.mapi (fun i pv -> (KT_Oper(k,o,i), Ptr.V_ptr pv)) l
  | TN_UWit _
  | TN_EWit _
  | TN_ESch _
  | TN_Prnt _
  | TN_Goal _
  | TN_UVar _  (* TODO #4 check *)
  | TN_Vari _ -> []

(** Test if a term is "free", that is occures not only unser binder
    and therefore should be normalised. This is important for closure,
    if we normalise all closed subterm under binders, PML loops *)
let is_free : Ptr.t -> pool -> bool =
  fun p po ->
    let p = find p po in
    match p with
    | Ptr.V_ptr _ -> true
    | Ptr.T_ptr t -> get_fs t po

(** Test if a nobox *)
let is_nobox : Ptr.t -> pool -> bool =
  fun p po ->
    let p = find p po in
    match p with
    | Ptr.V_ptr t -> get_bs t po
    | Ptr.T_ptr _ -> false

(** Test if normal *)
let is_normal : Ptr.t -> pool -> bool =
  fun p po ->
    let p = find p po in
    match p with
    | Ptr.V_ptr _  -> true
    | Ptr.T_ptr tp -> get_ns tp po
