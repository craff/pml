// A copy of a record with other fields.
include lib.nat
include lib.bool
include lib.list

type point = { x : nat ; y : nat ; z : nat }
type named⟨a⟩ = { name : a ; next : list⟨a⟩ ; size : nat }

val move : point ⇒ point = fun p { { p with x = S[p.x] } }
val flat : point ⇒ point = fun p { { p with y = 0, z = 0 } }
val _ : ∀p∈point, (move p).x ≡ S[p.x] = fun p { qed }
val _ : ∀p∈point, (move p).z ≡ p.z = fun p { qed }
val _ : flat { x = 1, y = 2, z = 3 } ≡ { x = 1, y = 0, z = 0 } = qed

// The type of the elements may change.
val rename : ∀a, named⟨a⟩ ⇒ a ⇒ named⟨a⟩ = fun r name { { r with name } }
val swap : point ⇒ point = fun p { { (move p) with y = p.z, z = p.y } }
val twice : point ⇒ point = fun p { { { p with x = 0 } with y = 0 } }
val _ : ∀p∈point, twice p ≡ { x = 0, y = 0, z = p.z } = fun p { qed }

// Two types have the field [low]: the name of the type is needed.
type small = { low : nat }
type large = { low : nat ; high : nat }
val lower : large ⇒ large = fun r { { (r : large) with low = 0 } }
val _ : ∀r∈large, (lower r).high ≡ r.high = fun r { qed }

// The argument of a constructor.
type rec tree = [ Leaf ; Node of { left : tree ; key : nat ; right : tree } ]
val rec insert : nat ⇒ tree ⇒ tree = fun k t {
  case t {
    Leaf    → Node[{ left = Leaf, key = k, right = Leaf }]
    Node[n] → if k ≤ n.key { Node[{ n with left = insert k n.left }] } else { Node[{ n with right = insert k n.right }] } } }
