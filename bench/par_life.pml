// The game of life on a square, where the cells outside are dead. There is a task for 16 rows.
include lib.bool
include lib.uint64
include lib.array
include lib.uint64_rec
include lib.vector

val last : uint64 = 1023u64
type row = vector⟨uint64,last⟩
type board = vector⟨row,last⟩

val dead : row = vector_init last (fun j { 0u64 })
// The number of living cells among three of a row.
val three : row ⇒ upto⟨last⟩ ⇒ uint64 = fun r j {
  let k = j + 1u64;
  let a = if j =? 0u64 { 0u64 } else { use pred_leq j last {} {}; vector_get last r (j - 1u64) };
  let b = if k ≤ last { vector_get last r k } else { 0u64 };
  a + vector_get last r j + b }
val next_row : row ⇒ row ⇒ row ⇒ row = fun above r below {
  vector_init last (fun j {
    let n = three above j + three r j + three below j;
    // the cell is counted
    if n =? 3u64 { 1u64 } else { if n =? 4u64 { vector_get last r j } else { 0u64 } } }) }
val next : board ⇒ board = fun t {
  par_init last 16u64 (fun i {
    let r = vector_get last t i;
    let k = i + 1u64;
    let above = if i =? 0u64 { dead } else { use pred_leq i last {} {}; vector_get last t (i - 1u64) };
    let below = if k ≤ last { vector_get last t k } else { dead };
    next_row above r below })
}
val rec #loop generations : ∀o, sized64⟨o⟩ ⇒ board ⇒ board = fun n t {
  case n { 0u64 → t | n + 1u64 → generations n (next t) } }

val start : board = vector_init last (fun i { vector_init last (fun j {
  if ((i * i * 7u64 + j * j * 3u64 + i * j) % 11u64) ≤ 3u64 { 1u64 } else { 0u64 } }) })
val hash : board ⇒ uint64 = fun x {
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
close dead start next_row next generations hash print_digits sized
val main : {} = print_digits (sized 64u64) (hash (generations (sized 100u64) start)); print "\n"
