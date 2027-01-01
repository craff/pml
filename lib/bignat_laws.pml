// The operations of lib/bignat.pml are the ones of [nat].
include lib.bool
include lib.nat
include lib.nat_proofs

// These names are hidden by the ones of the machine integers.
val nat_mul_comm : ∀m n∈nat, m * n ≡ n * m = mul_comm
val nat_mul_assoc : ∀m n p∈nat, m * (n * p) ≡ (m * n) * p = mul_assoc

include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_bound
include lib.uint64_rec
include lib.comparison
include lib.bignat

//// Digits //////////////////////////////////////////////////////////////////

// The greatest digit, and the greatest product with two more digits.
val top : uint64 = 4294967295u64
val greatest : uint64 = 18446744073709551615u64
val base_top : to_nat base ≡ S[to_nat top] = use to_nat_succ base {}; qed
val greatest_nat : to_nat greatest ≡ to_nat top *ₙ to_nat top +ₙ to_nat top +ₙ to_nat top =
  let p = top * top; let q = p + top; use mul_nat top top {}; use add_nat p top {}; use add_nat q top {}; qed
val most_plus : to_nat (top + base) ≡ to_nat top +ₙ to_nat base = use add_nat top base {}; qed
val greatest_next : greatest + 1u64 ≡ 0u64 = {}

val is_digit : uint64 ⇒ bool = fun x { x ≤ top }
val zero_digit : is_digit 0u64 = {}
val one_digit : is_digit 1u64 = {}
close base top greatest

val digit_leq : ∀x∈uint64, x < base ⇒ is_digit x = fun x h {
  use lt_nat x base; use base_top; use leq_nat x top; let m = to_nat x; let n = to_nat top;
  if m ≤ₙ n { qed } else { use not_leq_succ m n {}; lt_leq_absurd m S[n] {} {} } }

// A number below [greatest] has two digits.
val high_small : ∀q r m∈nat, q *ₙ S[m] +ₙ r ≤ₙ (m *ₙ m +ₙ m) +ₙ m ⇒ q ≤ₙ m = fun q r m h {
  if q ≤ₙ m { qed } else {
    let n : nat = S[m]; use not_leq_succ q m {}; use leq_refl n; use leq_mul n n q n {} {};
    let a = m *ₙ m +ₙ m; let b = a +ₙ m; use mul_n_succ m m; use nat_add_comm m (m *ₙ m); use nat_add_comm m a;
    show n *ₙ n ≡ S[b]; let p = q *ₙ n; use nat_add_comm p r; use leq_add_l r p; use nat_leq_trans p (p +ₙ r) b {} {};
    use nat_leq_trans S[b] p b {} {}; use leq_refl b; use leq_lt_succ b b {}; lt_leq_absurd b S[b] {} {} } }
val digits_of : ∀y∈uint64, to_nat y ≤ₙ to_nat greatest ⇒
    {} | is_digit (low32 y) | is_digit (high32 y) | to_nat y ≡ to_nat (low32 y) +ₙ to_nat base *ₙ to_nat (high32 y) = fun y h {
  let q = y / base; let r = y % base; use div_mod_nat y base; use mod_lt y base; use digit_leq r {};
  let m = to_nat top; let a = to_nat q; let b = to_nat r; let c = to_nat base; use base_top; use greatest_nat; use high_small a b m {}; use leq_nat q top;
  use nat_mul_comm a c; use nat_add_comm (a *ₙ c) b; qed }

// x * k + c + d, for four digits.
val one_step : ∀x k c d∈uint64, is_digit x ⇒ is_digit k ⇒ is_digit c ⇒ is_digit d ⇒
    {} | to_nat (x * k + c) ≡ to_nat x *ₙ to_nat k +ₙ to_nat c
       | to_nat (x * k + c + d) ≡ (to_nat x *ₙ to_nat k +ₙ to_nat c) +ₙ to_nat d
       | to_nat (x * k + c + d) ≤ₙ to_nat greatest = fun x k c d h1 h2 h3 h4 {
  let m = to_nat top; let a = to_nat x; let b = to_nat k; let e = to_nat c; let f = to_nat d; let g = to_nat greatest; use greatest_nat;
  use leq_nat x top; use leq_nat k top; use leq_nat c top; use leq_nat d top;
  let p = a *ₙ b; let t = m *ₙ m; use leq_mul a b m m {} {}; let s = p +ₙ e; let u = t +ₙ m; use nat_leq_add p e t m {} {};
  use nat_leq_add s f u m {} {}; let v = s +ₙ f; use nat_add_comm s f; use leq_add_l f s; use nat_leq_trans s v g {} {};
  use nat_add_comm p e; use leq_add_l e p; use nat_leq_trans p s g {} {};
  use mul_bound x k greatest {}; let w = x * k; use add_bound w c greatest {}; let z = w + c; use add_bound z d greatest {}; qed }

//// Values //////////////////////////////////////////////////////////////////

val rec value : bignat ⇒ nat = fun l { case l { [] → 0 | x :: l → to_nat x +ₙ to_nat base *ₙ value l } }
val rec digits : bignat ⇒ bool = fun l { case l { [] → true | x :: l → if is_digit x { digits l } else { false } } }

// What is under the digit that is computed: [a] is the rest of the value.
val swap_right : ∀a b c∈nat, (a +ₙ b) +ₙ c ≡ (a +ₙ c) +ₙ b = fun a b c {
  use nat_add_assoc a b c; use nat_add_comm b c; use nat_add_assoc a c b; qed }
val carry_up : ∀x lo hi b w∈nat, x ≡ lo +ₙ b *ₙ hi ⇒ lo +ₙ b *ₙ (w +ₙ hi) ≡ x +ₙ b *ₙ w = fun x lo hi b w h {
  let p = b *ₙ w; let q = b *ₙ hi; use mul_dist_l b w hi; use nat_add_comm p q; use nat_add_assoc lo q p; qed }

// l * k + c
val rec mul_add_law : ∀l∈bignat, digits l ⇒ ∀k c∈uint64, is_digit k ⇒ is_digit c ⇒
    {} | digits (big_mul_add l k c) | value (big_mul_add l k c) ≡ value l *ₙ to_nat k +ₙ to_nat c = fun l h0 k c h1 h2 {
  let b = to_nat base; let m = to_nat k; let n = to_nat c; use to_nat_zero; use zero_digit;
  case l {
    []     → if c =? 0u64 { use eq_equal c 0u64 {}; qed } else { use mul_n_zero b; use add_n_zero n; qed }
    x :: l →
      if is_digit x {
        use one_step x k c 0u64 {} {} {} {}; let y = x * k + c; use add_zero y; use digits_of y {};
        let hi = high32 y; let lo = low32 y; use mul_add_law l {} k hi {} {};
        let v = value l; let w = v *ₙ m; let a = to_nat x; use carry_up (to_nat y) (to_nat lo) (to_nat hi) b w {};
        let bv = b *ₙ v; use mul_dist_r a bv m; use nat_mul_assoc b v m; use swap_right (a *ₙ m) n (b *ₙ w); qed
      } else { ✂ } } }

//// Addition ////////////////////////////////////////////////////////////////

val swap4 : ∀x y p q∈nat, (x +ₙ y) +ₙ (p +ₙ q) ≡ (x +ₙ p) +ₙ (y +ₙ q) = fun x y p q {
  let r = p +ₙ q; let s = y +ₙ q; use nat_add_assoc x y r; use nat_add_assoc y p q; use nat_add_comm y p; use nat_add_assoc p y q; use nat_add_assoc x p s; qed }

val rec add_carry_law : ∀a b∈bignat, digits a ⇒ digits b ⇒ ∀c∈uint64, is_digit c ⇒
    {} | digits (big_add_carry a b c) | value (big_add_carry a b c) ≡ (value a +ₙ value b) +ₙ to_nat c = fun a b h1 h2 c h3 {
  let n = to_nat c; use one_digit; use to_nat_one;
  case (a, b) {
    ([], _)            → use mul_add_law b {} 1u64 c {} {}; use mul_n_one (value b); qed
    (x :: a1, [])      → use mul_add_law a {} 1u64 c {} {}; use mul_n_one (value a); use add_n_zero (value a); qed
    (x :: a1, y :: b1) →
      if is_digit x { if is_digit y {
        use one_step x 1u64 y c {} {} {} {}; use mul_one x; let i = to_nat x; let j = to_nat y; use mul_n_one i;
        let z = x + y + c; use digits_of z {}; let hi = high32 z; let lo = low32 z; use add_carry_law a1 b1 {} {} hi {};
        let v = value a1; let w = value b1; let k = to_nat base; let s = v +ₙ w; use carry_up (to_nat z) (to_nat lo) (to_nat hi) k s {};
        use mul_dist_l k v w; let p = k *ₙ v; let q = k *ₙ w; use swap_right (i +ₙ j) n (p +ₙ q); use swap4 i j p q; qed
      } else { ✂ } } else { ✂ } } }
val add_law : ∀a b∈bignat, digits a ⇒ digits b ⇒ {} | digits (big_add a b) | value (big_add a b) ≡ value a +ₙ value b = fun a b h1 h2 {
  use zero_digit; use to_nat_zero; use add_carry_law a b {} {} 0u64 {}; use add_n_zero (value a +ₙ value b); qed }

//// Comparison //////////////////////////////////////////////////////////////

val first_of : cmp ⇒ cmp ⇒ cmp = fun c d { case c { Ls → Ls | Eq → d | Gr → Gr } }
val rec compare_add : ∀p m n∈nat, compare (p +ₙ m) (p +ₙ n) ≡ compare m n = fun p m n { case p { Zero → qed | S[p] → use compare_add p m n; qed } }
val rec zero_law : ∀l∈bignat, big_is_zero l ≡ nat_eq (value l) 0 = fun l {
  use base_top; use to_nat_zero;
  case l { [] → qed | x :: l →
    let m = to_nat top; let v = value l; use zero_law l; use eq_nat x 0u64;
    if x =? 0u64 { use eq_equal x 0u64 {}; case v { Zero → use mul_n_zero S[m]; qed | S[w] → show to_nat base *ₙ v ≡ S[w +ₙ m *ₙ v]; qed } }
    else { use dec64 x {}; let i = to_nat (x - 1u64); let p = to_nat base *ₙ v; show value (x :: l) ≡ S[i +ₙ p]; qed } } }
// The highest digits decide.
val low_digits : ∀m x y v w∈nat, x ≤ₙ m ⇒ v <ₙ w ⇒ x +ₙ S[m] *ₙ v <ₙ y +ₙ S[m] *ₙ w = fun m x y v w h1 h2 {
  let b : nat = S[m]; let p = b *ₙ v; let q = b *ₙ w; use leq_lt_succ x m {}; use nat_add_comm x p; use nat_add_comm b p; use lt_add p x b {};
  use mul_n_succ b v; use lt_not_leq v w {}; use not_leq_succ w v {}; use leq_refl b; use leq_mul b S[v] b w {} {};
  use leq_add_l y q; use nat_lt_leq_trans (x +ₙ p) (b +ₙ p) q {} {}; use nat_lt_leq_trans (x +ₙ p) q (y +ₙ q) {} {}; qed }
val compare_digits : ∀m x y v w∈nat, x ≤ₙ m ⇒ y ≤ₙ m ⇒
    compare (x +ₙ S[m] *ₙ v) (y +ₙ S[m] *ₙ w) ≡ first_of (compare v w) (compare x y) = fun m x y v w h1 h2 {
  let b : nat = S[m]; let p = b *ₙ v; let q = b *ₙ w; let i = x +ₙ p; let j = y +ₙ q;
  case compare v w {
    Ls → use low_digits m x y v w {} {}; case compare i j { Ls → qed | Eq → ✂ | Gr → ✂ }
    Eq → use compare_eq v w {}; use nat_add_comm x p; use nat_add_comm y p; use compare_add p x y; qed
    Gr → use compare_sym v w; use low_digits m y x w v {} {}; use compare_sym i j; case compare j i { Ls → qed | Eq → ✂ | Gr → ✂ } } }
val first_assoc : ∀a b c∈cmp, first_of a (first_of b c) ≡ first_of (first_of a b) c = fun a b c { case a { Ls → qed | Eq → qed | Gr → qed } }

val rec compare_law : ∀a b∈bignat, digits a ⇒ digits b ⇒ ∀c∈cmp, big_compare_from a b c ≡ first_of (compare (value a) (value b)) c = fun a b h1 h2 c {
  case (a, b) {
    ([], _)            → use zero_law b; case value b { Zero → qed | S[_] → qed }
    (x :: a1, [])      → use zero_law a; case value a { Zero → qed | S[_] → qed }
    (x :: a1, y :: b1) →
      if is_digit x { if is_digit y {
        let m = to_nat top; let i = to_nat x; let j = to_nat y; use leq_nat x top; use leq_nat y top; use base_top;
        use compare_digits m i j (value a1) (value b1) {} {}; let d = compare i j; use compare64_nat x y;
        let e : cmp = if x < y { Ls } else { if x =? y { c } else { Gr } }; show e ≡ first_of d c;
        use compare_law a1 b1 {} {} e; use first_assoc (compare (value a1) (value b1)) d c; qed
      } else { ✂ } } else { ✂ } } }
val compare_is : ∀a b∈bignat, digits a ⇒ digits b ⇒ big_compare a b ≡ compare (value a) (value b) = fun a b h1 h2 {
  use compare_law a b {} {} Eq; case compare (value a) (value b) { Ls → qed | Eq → qed | Gr → qed } }

//// Subtraction /////////////////////////////////////////////////////////////

val digit_law : ∀b∈bignat, digits b ⇒ ∀c∈uint64, to_nat c ≤ₙ 1 ⇒
    {} | digits (other_digits b) | to_nat (first_digit b c) ≤ₙ S[to_nat top]
       | value b +ₙ to_nat c ≡ to_nat (first_digit b c) +ₙ to_nat base *ₙ value (other_digits b) = fun b h1 c h2 {
  let m = to_nat top; let n = to_nat c; let k = to_nat base;
  case b {
    []      → use mul_n_zero k; use add_n_zero n; use zero_leq m; use nat_leq_trans n 1 S[m] {} {}; qed
    y :: b1 → if is_digit y {
      let i = to_nat y; use leq_nat y top; use nat_leq_add i n m 1 {} {}; use nat_add_comm m 1; use base_top; use leq_nat base base; use leq_refl k;
      use add_bound y c base {}; use swap_right i n (k *ₙ value b1); qed } else { ✂ } } }

val borrow_none : ∀m x y v w∈nat, x ≤ₙ m ⇒ y +ₙ S[m] *ₙ w ≤ₙ x +ₙ S[m] *ₙ v ⇒ w ≤ₙ v = fun m x y v w h1 h2 {
  if w ≤ₙ v { qed } else { use nat_not_leq_lt v w {}; use low_digits m x y v w {} {}; let b : nat = S[m];
    lt_leq_absurd (x +ₙ b *ₙ v) (y +ₙ b *ₙ w) {} {} } }
val borrow_one : ∀m x y v w∈nat, x <ₙ y ⇒ y +ₙ S[m] *ₙ w ≤ₙ x +ₙ S[m] *ₙ v ⇒ S[w] ≤ₙ v = fun m x y v w h1 h2 {
  if v ≤ₙ w {
    let b : nat = S[m]; let p = b *ₙ v; let q = b *ₙ w; use leq_refl b; use leq_mul b v b w {} {}; use leq_refl y; use nat_leq_add y p y q {} {};
    use nat_add_comm x p; use nat_add_comm y p; use lt_add p x y {}; use nat_lt_leq_trans (x +ₙ p) (y +ₙ p) (y +ₙ q) {} {};
    lt_leq_absurd (x +ₙ p) (y +ₙ q) {} {}
  } else { use not_leq_succ v w {}; qed } }
val put_back : ∀b d y r w∈nat, (d +ₙ b *ₙ r) +ₙ (y +ₙ b *ₙ w) ≡ (d +ₙ y) +ₙ b *ₙ (r +ₙ w) = fun b d y r w {
  use mul_dist_l b r w; use swap4 d y (b *ₙ r) (b *ₙ w); qed }

val rec minus_add : ∀m n∈nat, n ≤ₙ m ⇒ (m -ₙ n) +ₙ n ≡ m = fun m n h {
  case (m, n) { (Zero, Zero) → qed | (S[_], Zero) → use add_n_zero m; qed | (Zero, S[_]) → ✂ | (S[m], S[n]) → use minus_add m n {}; use add_n_succ (m -ₙ n) n; qed } }

val no_borrow : ∀x y∈uint64, is_digit x ⇒ y ≤ x ⇒ {} | is_digit (x - y) | to_nat (x - y) +ₙ to_nat y ≡ to_nat x = fun x y h1 h2 {
  let i = to_nat x; let j = to_nat y; let d = x - y; use leq_nat y x; use sub_nat x y {}; use minus_leq i j; use minus_add i j {};
  use leq_nat d x; use leq_trans64 d x top {} {}; qed }
val with_borrow : ∀x y∈uint64, is_digit x ⇒ ¬ y ≤ x ⇒ to_nat y ≤ₙ S[to_nat top] ⇒
    {} | is_digit (x + base - y) | to_nat (x + base - y) +ₙ to_nat y ≡ to_nat x +ₙ to_nat base = fun x y h1 h2 h3 {
  let i = to_nat x; let j = to_nat y; let m = to_nat top; let k = to_nat base; let s = x + base; use base_top; use most_plus;
  use leq_nat x top; use leq_nat y x; use leq_refl k; use nat_leq_add i k m k {} {}; let u = top + base; use add_bound x base u {};
  use leq_add_l i k; use nat_leq_trans j k (i +ₙ k) {} {}; use leq_nat y s; use sub_nat s y {}; use minus_add (i +ₙ k) j {};
  let d = s - y; let e = to_nat d; use leq_nat d top;
  if e ≤ₙ m { qed } else {
    use not_leq_succ e m {}; use not_leq_succ j i {}; let n : nat = S[i]; use nat_leq_add k n e j {} {}; use add_n_succ k i; use nat_add_comm k i;
    let t = i +ₙ k; use leq_refl t; use leq_lt_succ t t {}; lt_leq_absurd t S[t] {} {} } }

val rec sub_carry_law : ∀a b∈bignat, digits a ⇒ digits b ⇒ ∀c∈uint64, to_nat c ≤ₙ 1 ⇒ value b +ₙ to_nat c ≤ₙ value a ⇒
    {} | digits (big_sub_carry a b c) | value (big_sub_carry a b c) +ₙ (value b +ₙ to_nat c) ≡ value a = fun a b h1 h2 c h3 h4 {
  let t = value b +ₙ to_nat c; use to_nat_zero; use to_nat_one;
  case a {
    []      → case t { Zero → qed | S[_] → ✂ }
    x :: a1 → if is_digit x {
      use digit_law b {} c {}; let y = first_digit b c; let b1 = other_digits b; let m = to_nat top; let k = to_nat base; use base_top;
      let i = to_nat x; let j = to_nat y; let v = value a1; let w = value b1; use leq_nat x top; use leq_nat y x;
      if y ≤ x {
        use borrow_none m i j v w {} {}; use add_n_zero w; use sub_carry_law a1 b1 {} {} 0u64 {} {}; use no_borrow x y {} {};
        let d = to_nat (x - y); let r = value (big_sub_carry a1 b1 0u64); use put_back k d j r w; qed
      } else {
        use nat_not_leq_lt i j {}; use borrow_one m i j v w {} {}; use add_n_succ w 0; use add_n_zero w; use sub_carry_law a1 b1 {} {} 1u64 {} {};
        use with_borrow x y {} {} {}; let d = to_nat (x + base - y); let r = value (big_sub_carry a1 b1 1u64); use put_back k d j r w;
        let q = r +ₙ w; use add_n_succ r w; use mul_n_succ k q; use nat_add_assoc i k (k *ₙ q); qed
      } } else { ✂ } } }
val sub_law : ∀a b∈bignat, digits a ⇒ digits b ⇒ value b ≤ₙ value a ⇒ {} | digits (big_sub a b) | value (big_sub a b) +ₙ value b ≡ value a =
  fun a b h1 h2 h3 { use to_nat_zero; use add_n_zero (value b); use sub_carry_law a b {} {} 0u64 {} {}; qed }

//// Conversion and powers ///////////////////////////////////////////////////

val leq_greatest : ∀x∈uint64, x ≤ greatest = fun x {
  let g = greatest;
  if x ≤ g { qed } else {
    use not_leq_lt g x {}; use sub_pos x g {}; let d = x - g; use pos_leq_one d {}; use sub_add x g; use add_comm d g; use lt_leq g x {};
    use add_no_carry g 1u64 d {} {}; use greatest_next; use to_nat_one; use to_nat_zero; let n = to_nat g; use nat_add_comm n 1; let w = g + 1u64; show to_nat w ≡ Zero; show to_nat w ≡ S[n]; ✂ } }
val of_u64_law : ∀x∈uint64, {} | digits (big_of_u64 x) | value (big_of_u64 x) ≡ to_nat x = fun x {
  use leq_greatest x; use leq_nat x greatest; use digits_of x {}; let k = to_nat base; let n = to_nat (high32 x); use mul_n_zero k; use add_n_zero n; qed }

val rec power : nat ⇒ nat ⇒ nat = fun k n { case n { 0 → 1 | S[n] → k *ₙ power k n } }
val rec mul_times_law : ∀m∈nat, ∀o, ∀n∈sized64⟨o⟩, to_nat n.int ≡ m ⇒ ∀k∈uint64, is_digit k ⇒ ∀l∈bignat, digits l ⇒
    {} | digits (mul_times n k l) | value (mul_times n k l) ≡ value l *ₙ power (to_nat k) m = fun m n e k h1 l h2 {
  let v = value l; let i = n.int; let b = to_nat k; use to_nat_zero; use zero_digit;
  case m {
    Zero → use to_nat_inj i 0u64 {}; use mul_n_one v; case n { 0u64 → qed | p + 1u64 → ✂ }
    S[q] →
      case n {
        0u64     → use eq_equal i 0u64 {}; ✂
        p + 1u64 →
          use dec64 i {}; let j = i - 1u64; show to_nat j ≡ q; show p.int ≡ j;
          use mul_add_law l {} k 0u64 {} {}; use add_n_zero (v *ₙ b); let l' = big_mul_add l k 0u64;
          use mul_times_law q p {} k {} l' {}; use nat_mul_assoc v b (power b q); qed } } }
