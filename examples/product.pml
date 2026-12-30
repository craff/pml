// The product of an array, which stops at the first zero. The error is a continuation, and it receives the
// proof that the product is zero: so the result is proved, also after an error.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.error

// What we compute: the product of the [k + 1] elements from the index [p].
val rec product : ∀i, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,uint64⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, fits⟨ix,t,p,k.int⟩ ⇒ uint64 =
  fun ix t k p h {
    let d = k.int; use fits_first ix t p d {}; let x = array_get t p;
    case k {
      0u64     → x
      l + 1u64 → use fits_next ix t p d {} {}; let e = d - 1u64; show l.int ≡ e;
                 x * product ix t l (ix.shift p 1u64) {}
    }
  }

val mul_zero : ∀n∈uint64, n * 0u64 ≡ 0u64 = fun n {
  let y = n * 0u64; use mul_dist n 0u64 0u64; use add_sub y y; use sub_self y; qed }
val zero_mul : ∀n∈uint64, 0u64 * n ≡ 0u64 = fun n { use mul_comm 0u64 n; use mul_zero n; qed }

// The same, multiplied by [acc].
val rec #loop fast : ∀i, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,uint64⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, ∀h∈fits⟨ix,t,p,k.int⟩,
    ∀acc∈uint64, neg⟨acc * product ix t k p h ≡ 0u64⟩ → (∃r, r∈(uint64 | r ≡ acc * product ix t k p h)) =
  fun ix t k p h acc fail {
    let d = k.int; use fits_first ix t p d {}; let x = array_get t p;
    if x =? 0u64 {
      use eq_equal x 0u64 {}; use mul_zero acc;
      case k {
        0u64     → fail {}
        l + 1u64 → use fits_next ix t p d {} {}; let e = d - 1u64; show l.int ≡ e;
                   let r = product ix t l (ix.shift p 1u64) {}; use zero_mul r; fail {}
      }
    } else {
      case k {
        0u64     → acc * x
        l + 1u64 → use fits_next ix t p d {} {}; let e = d - 1u64; show l.int ≡ e;
                   let r = product ix t l (ix.shift p 1u64) {}; use mul_assoc acc x r;
                   fast ix t l (ix.shift p 1u64) {} (acc * x) fail
      }
    }
  }

// The error is caught here: the function is total again, and its result is the product.
val array_product : ∀i, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,uint64⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, ∀h∈fits⟨ix,t,p,k.int⟩,
    (∃r, r∈(uint64 | r ≡ product ix t k p h)) = fun ix t k p h {
  let r = product ix t k p h; use mul_comm 1u64 r; use mul_one r; show 1u64 * r ≡ r;
  let run : (neg⟨1u64 * product ix t k p h ≡ 0u64⟩ → (∃r, r∈(uint64 | r ≡ product ix t k p h))) =
    fun fail { let r = fast ix t k p h 1u64 fail; r };
  delim { catch run (fun z { 0u64 }) } }

// So the equality is known by all the programs that use this function.
val product_law : ∀i, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,uint64⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, ∀h∈fits⟨ix,t,p,k.int⟩,
    array_product ix t k p h ≡ product ix t k p h = fun ix t k p h { let r = array_product ix t k p h; qed }

close product fast array_product
val print_product : uint64 ⇒ {} = fun first {
  let t = array_init 0u64 9u64 (fun i { i + first });
  if array_min t ≤ array_max t {
    let d = array_max t - array_min t; use fits_all index_u64 t {};
    let p = array_min t; let k = sized d; let r = array_product index_u64 t k p {};
    print_nat (to_nat (r % 11u64)); print "\n"
  } else { {} } }
val main : {} = print_product 0u64; print_product 1u64
