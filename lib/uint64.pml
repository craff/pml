// Machine integers: unsigned, 64 bits, computing modulo 2^64.
include lib.bool
include lib.nat

// Operations on unary integers, whose symbols are used below for uint64.
infix (+ₙ) = nat_add priority 3 left associative
infix (-ₙ) = nat_minus priority 3 left associative
infix (*ₙ) = nat_mul priority 2 left associative
infix (≤ₙ) = nat_leq priority 5 non associative
infix (<ₙ) = nat_lt priority 5 non associative

val nat_add   : nat ⇒ nat ⇒ nat = add
val nat_minus : nat ⇒ nat ⇒ nat = minus
val nat_mul   : nat ⇒ nat ⇒ nat = mul
val nat_leq   : nat ⇒ nat ⇒ bool = leq
val nat_lt    : nat ⇒ nat ⇒ bool = lt
val nat_eq    : nat ⇒ nat ⇒ bool = eq

type uint64 = primitive⟨uint64⟩

infix (+) = add priority 3 left associative
infix (-) = minus priority 3 left associative
infix (*) = mul priority 2 left associative
infix (/) = div priority 2 left associative
infix (%) = mod priority 2 left associative
infix (≤) = leq priority 5 non associative
infix (<) = lt priority 5 non associative
infix (=?) = eq priority 5 non associative

val (+)  : uint64 ⇒ uint64 ⇒ uint64 = primitive uint64_add
val (-)  : uint64 ⇒ uint64 ⇒ uint64 = primitive uint64_sub
val (*)  : uint64 ⇒ uint64 ⇒ uint64 = primitive uint64_mul
val (≤)  : uint64 ⇒ uint64 ⇒ bool   = primitive uint64_leq
val (<)  : uint64 ⇒ uint64 ⇒ bool   = primitive uint64_lt
val (=?) : uint64 ⇒ uint64 ⇒ bool   = primitive uint64_eq

type pos64 = ∃n, n∈(uint64 | 0u64 < n)

val (/) : uint64 ⇒ pos64 ⇒ uint64 = primitive uint64_div
val (%) : uint64 ⇒ pos64 ⇒ uint64 = primitive uint64_rem

// Operations on the bits. The shifts may be larger than the size: the first one fills with zeros,
// and the second one fills with zeros.
val u64_and : uint64 ⇒ uint64 ⇒ uint64 = primitive uint64_and
val u64_or  : uint64 ⇒ uint64 ⇒ uint64 = primitive uint64_or
val u64_xor : uint64 ⇒ uint64 ⇒ uint64 = primitive uint64_xor
val u64_shl : uint64 ⇒ uint64 ⇒ uint64 = primitive uint64_shl
val u64_shr : uint64 ⇒ uint64 ⇒ uint64 = primitive uint64_shr

// The value of a machine integer. It takes a time proportional to the value:
// this is for proofs.
val to_nat : uint64 ⇒ nat = primitive uint64_to_nat

//// Laws relating the operations and the values /////////////////////////////

val to_nat_inj : ∀x y∈uint64, to_nat x ≡ to_nat y ⇒ x ≡ y =
  fun x y h { axiom }

val to_nat_zero : to_nat 0u64 ≡ Zero = axiom

val to_nat_succ : ∀x∈uint64, 0u64 < x ⇒ to_nat x ≡ succ (to_nat (x - 1u64)) =
  fun x h { axiom }

val eq_nat  : ∀x y∈uint64, (x =? y) ≡ nat_eq (to_nat x) (to_nat y) =
  fun x y { axiom }

val leq_nat : ∀x y∈uint64, (x ≤ y) ≡ (to_nat x ≤ₙ to_nat y) =
  fun x y { axiom }

val lt_nat  : ∀x y∈uint64, (x < y) ≡ (to_nat x <ₙ to_nat y) =
  fun x y { axiom }

// The hypothesis says that there is no overflow.
val add_nat : ∀x y∈uint64, x ≤ x + y ⇒ to_nat (x + y) ≡ to_nat x +ₙ to_nat y =
  fun x y h { axiom }

val sub_nat : ∀x y∈uint64, y ≤ x ⇒ to_nat (x - y) ≡ to_nat x -ₙ to_nat y =
  fun x y h { axiom }

val mul_nat : ∀x∈uint64, ∀y∈pos64, (x * y) / y ≡ x
              ⇒ to_nat (x * y) ≡ to_nat x *ₙ to_nat y =
  fun x y h { axiom }

val div_mod_nat : ∀x∈uint64, ∀y∈pos64,
              to_nat x ≡ to_nat (x / y) *ₙ to_nat y +ₙ to_nat (x % y) =
  fun x y { axiom }

val mod_lt : ∀x∈uint64, ∀y∈pos64, x % y < y =
  fun x y { axiom }

//// Laws of the ring ////////////////////////////////////////////////////////

val add_comm : ∀x y∈uint64, x + y ≡ y + x = fun x y { axiom }
val add_assoc : ∀x y z∈uint64, x + (y + z) ≡ (x + y) + z = fun x y z { axiom }
val add_zero : ∀x∈uint64, x + 0u64 ≡ x = fun x { axiom }
val add_sub : ∀x y∈uint64, (x + y) - y ≡ x = fun x y { axiom }
val sub_add : ∀x y∈uint64, (x - y) + y ≡ x = fun x y { axiom }
val mul_comm : ∀x y∈uint64, x * y ≡ y * x = fun x y { axiom }
val mul_assoc : ∀x y z∈uint64, x * (y * z) ≡ (x * y) * z = fun x y z { axiom }
val mul_one : ∀x∈uint64, x * 1u64 ≡ x = fun x { axiom }
val mul_dist : ∀x y z∈uint64, x * (y + z) ≡ x * y + x * z = fun x y z { axiom }
