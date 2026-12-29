// Shortest paths between all the nodes of a graph, with the algorithm of Floyd and Warshall.
// Each step computes a new matrix, with a task for 40 rows.
include lib.bool
include lib.uint64
include lib.array
include lib.uint64_rec
include lib.vector

val last : uint64 = 799u64
type row = vector⟨uint64,last⟩
type matrix = vector⟨row,last⟩

// Half of the edges are missing: their length is greater than all the paths.
val start : matrix = vector_init last (fun i { vector_init last (fun j {
  if i =? j { 0u64 } else {
    let x = (i * i * 7919u64 + j * 7907u64 + i * j) % 200u64;
    if x < 100u64 { x + 1u64 } else { 1000000u64 } } }) })
// The paths that may use the node [k].
val step : upto⟨last⟩ ⇒ matrix ⇒ matrix = fun k t {
  let through = vector_get last t k;
  par_init last 40u64 (fun i {
    let r = vector_get last t i; let d = vector_get last r k;
    vector_init last (fun j {
      let x = vector_get last r j; let y = d + vector_get last through j;
      if y < x { y } else { x } }) })
}
val paths : matrix ⇒ matrix = fun t { down last step (sized last) {} t }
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
close start step paths hash print_digits sized
val main : {} = print_digits (sized 64u64) (hash (paths start)); print "\n"
