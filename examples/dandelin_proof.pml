// The theorem of Dandelin: a plane cuts a cone. The two spheres that are tangent to the cone and to the plane touch the plane at the points F1 and
// F2, and the line of the cone by a point P of the section at T1 and T2. Then PF1 = PT1 and PF2 = PT2, so PF1 + PF2 is the distance T1T2 between
// two circles of the cone, which is the same for all the points P: the section is an ellipse, and F1 and F2 are its foci.
// The coordinates are integers: a figure with rational coordinates is the same, with another unit.
include lib.bool
include lib.nat
include lib.uint64
include lib.nat_proofs
include lib.order
include lib.int
include lib.int_proofs
include lib.int_ring
include lib.int_abs

type point = { x : int ; y : int ; z : int }
val vector_from : point ⇒ point ⇒ point = fun p q { { x = q.x - p.x, y = q.y - p.y, z = q.z - p.z } }
val sum_of : point ⇒ point ⇒ point = fun u v { { x = u.x + v.x, y = u.y + v.y, z = u.z + v.z } }
val product : point ⇒ point ⇒ int = fun u v { (u.x * v.x + u.y * v.y) + u.z * v.z }
val square_of : point ⇒ int = fun u { product u u }
// The square of the distance, and when the angle at [q] is right.
val distance2 : point ⇒ point ⇒ int = fun p q { square_of (vector_from p q) }

val exchange : ∀a b c d∈int, (a + b) + (c + d) ≡ (a + c) + (b + d) = fun a b c d {
  use add_associative (a + b) c d; use add_swap a b c; use add_associative (a + c) b d; qed }
val product_sum : ∀u v w∈point, product (sum_of u v) w ≡ product u w + product v w = fun u v w {
  use mul_dist_right u.x v.x w.x; use mul_dist_right u.y v.y w.y; use mul_dist_right u.z v.z w.z;
  use exchange (u.x * w.x) (v.x * w.x) (u.y * w.y) (v.y * w.y);
  use exchange (u.x * w.x + u.y * w.y) (v.x * w.x + v.y * w.y) (u.z * w.z) (v.z * w.z); qed }
val product_sym : ∀u v∈point, product u v ≡ product v u = fun u v {
  use mul_commutative u.x v.x; use mul_commutative u.y v.y; use mul_commutative u.z v.z; qed }

//// Right angles ////////////////////////////////////////////////////////////

val pythagoras_sum : ∀u v∈point, product u v ≡ Zero ⇒ square_of (sum_of u v) ≡ square_of u + square_of v = fun u v _ {
  let w = sum_of u v; use product_sum u v w; use product_sym u w; use product_sym v w; use product_sum u v u; use product_sum u v v;
  use product_sym v u; let a = product u u; let b = product v v; use add_zero_right a;
  show product w u ≡ a; show product w v ≡ b; show product w w ≡ a + b; qed }
val steps : ∀a b c∈int, (b - a) + (c - b) ≡ c - a = fun a b c {
  use add_commutative (b - a) (c - b); use sub_associative3 (c - b) b a; use sub_associative2 c b b; use add_inv2 b; use sub_associative c b b;
  use add_commutative (c - b) b; use sub_associative3 b c b; use add_commutative b c; use sub_associative3 c b b; use add_zero_right c; qed }
val path : ∀p q r∈point, sum_of (vector_from p q) (vector_from q r) ≡ vector_from p r = fun p q r {
  use steps p.x q.x r.x; use steps p.y q.y r.y; use steps p.z q.z r.z;
  let ux = q.x - p.x; let uy = q.y - p.y; let uz = q.z - p.z; let vx = r.x - q.x; let vy = r.y - q.y; let vz = r.z - q.z;
  let wx = r.x - p.x; let wy = r.y - p.y; let wz = r.z - p.z; qed }
type right⟨p:τ,q:τ,r:τ⟩ = {} | product (vector_from p q) (vector_from q r) ≡ Zero
val pythagoras : ∀p q r∈point, right⟨p,q,r⟩ ⇒ distance2 p r ≡ distance2 p q + distance2 q r = fun p q r _ {
  use pythagoras_sum (vector_from p q) (vector_from q r) {}; use path p q r; qed }

// A line that is tangent to a sphere makes a right angle with the radius: the two tangents from a point have the same length.
val cancel_right : ∀a b c∈int, a + c ≡ b + c ⇒ a ≡ b = fun a b c _ {
  use sub_associative3 a c c; use sub_associative3 b c c; use add_inv2 c; use add_zero_right a; use add_zero_right b; qed }
val tangent_law : ∀p c s t∈point, right⟨p,s,c⟩ ⇒ right⟨p,t,c⟩ ⇒ distance2 s c ≡ distance2 t c ⇒ distance2 p s ≡ distance2 p t = fun p c s t _ _ _ {
  use pythagoras p s c {}; use pythagoras p t c {}; use cancel_right (distance2 p s) (distance2 p t) (distance2 s c) {}; qed }

//// Lengths /////////////////////////////////////////////////////////////////

val sum_zero : ∀m n∈nat, m + n ≡ Zero ⇒ m ≡ n = fun m n _ {
  use add_nat m n; case m { Zero → case n { Zero → qed | S[k] → qed } | S[k] → let r = k +ₙ n; qed } }
val same_square : ∀m n∈nat, m * m ≡ n * n ⇒ m ≡ n = fun m n _ {
  let k = n + opp m; let s = m + n; let u = n * m; let q = m * m;
  use mul_dist_right n (opp m) s; use mul_opp_left m s; use mul_dist_left n m n; use mul_dist_left m m n; use mul_commutative m n;
  use add_commutative u q; let t = u + q; use add_inv t; show n * s ≡ t; show m * s ≡ t; show k * s ≡ Zero; use abs_mul k s; let a = abs k; let b = abs s;
  case a {
    Zero → use abs_zero k {}; use add_opp n m; use sub_associative2 n m m; use add_inv2 m; use add_zero_right n; use add_commutative (n - m) m; qed
    S[i] → case b { Zero → use abs_zero s {}; use sum_zero m n {}; qed | S[j] → let r = i *ₙ b; let r = j +ₙ r; qed } } }
// [m] is the distance between [p] and [q].
type distance⟨p:τ,q:τ,m:τ⟩ = {} | m * m ≡ distance2 p q
val same_tangent : ∀p c s t∈point, ∀m n∈nat, right⟨p,s,c⟩ ⇒ right⟨p,t,c⟩ ⇒ distance2 s c ≡ distance2 t c ⇒ distance⟨p,s,m⟩ ⇒ distance⟨p,t,n⟩ ⇒
  m ≡ n = fun p c s t m n _ _ _ _ _ { use tangent_law p c s t {} {} {}; use same_square m n {}; qed }

//// The theorem /////////////////////////////////////////////////////////////

// A point of the section, the points T1 and T2 of its line, and the lengths PF1, PF2, PT1, PT2, OT1 and OT2.
type on_line = { p : point ; t1 : point ; t2 : point ; pf1 : nat ; pf2 : nat ; pt1 : nat ; pt2 : nat ; ot1 : nat ; ot2 : nat }
// The cone has its top at [o], and the centers of the spheres are [c1] and [c2]. The lines PF1 and PF2 are in the plane, and the line of the
// cone goes by o, T1, P and T2, in this order.
type touches⟨o:τ,c:τ,f:τ,p:τ,t:τ⟩ = {} | product (vector_from p f) (vector_from f c) ≡ Zero | product (vector_from p t) (vector_from t c) ≡ Zero
  | product (vector_from o t) (vector_from t c) ≡ Zero | distance2 f c ≡ distance2 t c
type on_section⟨o:τ,c1:τ,c2:τ,f1:τ,f2:τ,l:τ⟩ = {} | l.pf1 * l.pf1 ≡ distance2 l.p f1 | l.pf2 * l.pf2 ≡ distance2 l.p f2 | l.pt1 * l.pt1 ≡ distance2 l.p l.t1 | l.pt2 * l.pt2 ≡ distance2 l.p l.t2
 
  | l.ot1 * l.ot1 ≡ distance2 o l.t1 | l.ot2 * l.ot2 ≡ distance2 o l.t2 | (l.ot1 + l.pt1) + l.pt2 ≡ l.ot2

val sum_is : ∀o c1 c2 f1 f2∈point, ∀l∈on_line, touches⟨o,c1,f1,l.p,l.t1⟩ ⇒ touches⟨o,c2,f2,l.p,l.t2⟩ ⇒ on_section⟨o,c1,c2,f1,f2,l⟩ ⇒
    (l.pf1 + l.pf2) + l.ot1 ≡ l.ot2 = fun o c1 c2 f1 f2 l _ _ _ {
  use same_tangent l.p c1 f1 l.t1 l.pf1 l.pt1 {} {} {} {} {}; use same_tangent l.p c2 f2 l.t2 l.pf2 l.pt2 {} {} {} {} {};
  use add_commutative (l.pf1 + l.pf2) l.ot1; use add_associative l.ot1 l.pf1 l.pf2; qed }
// PF1 + PF2 is the same for two points of the section.
val dandelin : ∀o c1 c2 f1 f2∈point, ∀l m∈on_line, touches⟨o,c1,f1,l.p,l.t1⟩ ⇒ touches⟨o,c2,f2,l.p,l.t2⟩ ⇒ on_section⟨o,c1,c2,f1,f2,l⟩ ⇒
    touches⟨o,c1,f1,m.p,m.t1⟩ ⇒ touches⟨o,c2,f2,m.p,m.t2⟩ ⇒ on_section⟨o,c1,c2,f1,f2,m⟩ ⇒ l.pf1 + l.pf2 ≡ m.pf1 + m.pf2 =
  fun o c1 c2 f1 f2 l m _ _ _ _ _ _ {
    use sum_is o c1 c2 f1 f2 l {} {} {}; use sum_is o c1 c2 f1 f2 m {} {} {};
    use same_tangent o c1 l.t1 m.t1 l.ot1 m.ot1 {} {} {} {} {}; use same_tangent o c2 l.t2 m.t2 l.ot2 m.ot2 {} {} {} {} {};
    use cancel_right (l.pf1 + l.pf2) (m.pf1 + m.pf2) l.ot1 {}; qed }
