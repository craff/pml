// The same functions on arrays of integers, of arrays and of lazy values: the compiler
// copies them, with a representation of the elements for each use.
include lib.bool
include lib.list
include lib.uint64
include lib.array

val get : ∀a, a ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ a = fun d t i { if inside t i { array_get t i } else { d } }
val make : ∀a, uint64 ⇒ (uint64 ⇒ a) ⇒ array⟨uint64,a⟩ = fun n f { array_init 0u64 n f }
val swap : ∀a, a ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ a ⇒ array⟨uint64,a⟩ = fun d t i x {
  if inside t i { array_set t i x } else { t } }
type row = array⟨uint64,uint64⟩

val twice : (uint64 ⇒ uint64) ⇒ row ⇒ row = fun f t { array_map f (array_map f t) }
val iter : ∀a, (a ⇒ a) ⇒ a ⇒ a = fun f x { f (f x) }

val same : uint64 ⇒ uint64 ⇒ {} = fun x y { if x =? y { print "ok\n" } else { print "wrong\n" } }
val main : {} =
  let m = make 4u64 (fun i { make 5u64 (fun j { i * 10u64 + j }) });
  let e = array_init 0u64 0u64 (fun i { i });
  same (get 0u64 (get e m 3u64) 2u64) 32u64;
  let lazys = make 4u64 (fun i { lazy { get e m i } });
  same (get 0u64 (force (get (lazy { e }) lazys 2u64)) 5u64) 25u64;
  let m2 = swap e m 1u64 (twice (fun x { x + 7u64 }) (get e m 1u64));
  same (get 0u64 (get e m2 1u64) 1u64) 25u64;
  let f = iter (fun f x { f (x + 1u64) }) (fun x { x * 2u64 });
  same (get 0u64 (array_map f (get e m 2u64)) 3u64) 50u64;
  // the function is only known when the program runs
  let g : uint64 ⇒ uint64 = if get 0u64 e 0u64 =? 0u64 { fun x { x + 1u64 } } else { fun x { x } };
  same (get 0u64 (make 3u64 g) 3u64) 4u64
