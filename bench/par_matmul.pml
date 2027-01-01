// Product of two square matrices of integers. There are at most 64 tasks.
// The indexes are proved to be between the bounds, so there is no test.
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include lib.uint64_rec
include lib.vector
include lib.vector_par

val last : uint64 = 499u64
type row = vector⟨uint64,last⟩
type matrix = vector⟨row,last⟩

val make : uint64 ⇒ matrix = fun seed {
  vector_init last (fun i { vector_init last (fun j { ((i * 31u64 + j) * seed) % 101u64 }) }) }
// The sum of the products, from the index [k] to 0.
val rec #loop dot : matrix ⇒ row ⇒ upto⟨last⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, k.int ≤ last ⇒ uint64 ⇒ uint64 =
  fun y r j k h acc {
    let i = k.int;
    let acc = acc + vector_get last r i * vector_get last (vector_get last y i) j;
    case k { 0u64 → acc | p + 1u64 → use pred_leq i last {} {}; dot y r j p {} acc }
  }
val product : matrix ⇒ matrix ⇒ matrix = fun x y {
  par_init 6 last (fun i {
    let r = vector_get last x i; vector_init last (fun j { dot y r j (sized last) {} 0u64 }) })
}
val hash : matrix ⇒ uint64 = fun x {
  down last (fun i acc {
    let r = vector_get last x i;
    down last (fun j acc { (acc * 31u64 + vector_get last r j) % 1099511627776u64 }) (sized last) {} acc
  }) (sized last) {} 0u64 }
val rec print_digits : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ {} = fun k n {
  case k {
    0u64 → {}
    k + 1u64 → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close make dot product hash print_digits sized
val main : {} = print_digits (sized 64u64) (hash (product (make 7u64) (make 13u64))); print "\n"
