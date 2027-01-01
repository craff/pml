// Functions that do not receive all their arguments at once, and arrays and records that they update: each call must see the old values.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.array
include lib.string_print
include lib.chars

type cells = array⟨uint64,uint64⟩
val get : cells ⇒ uint64 ⇒ uint64 = fun t i { if inside t i { array_get t i } else { 999u64 } }
val put : cells ⇒ uint64 ⇒ uint64 ⇒ cells = fun t i x { if inside t i { array_set t i x } else { t } }
val new : uint64 ⇒ cells = fun n { array_init 0u64 n (fun i { i }) }
val line : list⟨uint64⟩ ⇒ {} = fun l { iter (fun n { print_str (decimal n); print " " }) l; print "\n" }
val both : cells ⇒ cells ⇒ cells ⇒ {} = fun a b c { line (get a 0u64 :: get a 1u64 :: get b 0u64 :: get b 1u64 :: get c 0u64 :: get c 1u64 :: []) }

// The same array is given once, and updated twice.
val twice : {} ⇒ {} = fun _ { let t = new 3u64; let f = put t; let a = f 0u64 7u64; let b = f 1u64 8u64; both a b t }
// Two arguments are given, then the last one.
val two_then_one : {} ⇒ {} = fun _ { let t = new 3u64; let f = put t 0u64; let a = f 7u64; let b = f 8u64; both a b t }
// The partial application is the last use of the array, but it is called several times.
val often : (uint64 ⇒ cells) ⇒ {} = fun f { both (f 1u64) (f 2u64) (f 3u64) }
val given : {} ⇒ {} = fun _ { often (put (new 3u64) 1u64) }
// A function chosen during the evaluation, with a different number of arguments.
val add_to : uint64 ⇒ cells ⇒ uint64 ⇒ uint64 ⇒ cells = fun n t i x { put t i (n + x) }
val chosen : bool ⇒ cells ⇒ uint64 ⇒ uint64 ⇒ cells = fun b { if b { put } else { add_to 100u64 } }
val choices : {} ⇒ {} = fun _ {
  let t = new 3u64; let f = chosen true t; let g = chosen false t; both (f 0u64 5u64) (g 0u64 5u64) (f 1u64 6u64); both (g 1u64 6u64) t (g 2u64 1u64) }
// In a list, in a record, and given to functions of the library.
val in_list : {} ⇒ {} = fun _ {
  let t = new 3u64; let l = map (fun i { put t i }) (0u64 :: 1u64 :: []);
  iter (fun (f:uint64 ⇒ cells) { let a = f 40u64; let b = f 41u64; both a b t }) l }
type machine = { cells : cells ; write : uint64 ⇒ uint64 ⇒ cells }
val in_record : {} ⇒ {} = fun _ {
  let t = new 3u64; let m : machine = { cells = t, write = put t };
  let n : machine = { (m : machine) with cells = m.write 0u64 50u64 }; both n.cells m.cells (n.write 1u64 51u64) }
val folded : {} ⇒ {} = fun _ {
  let t = new 3u64; let u = fold_left (fun a i { put a i (get a i + 10u64) }) t (0u64 :: 1u64 :: 0u64 :: []); both u t (fold_left (fun (a:cells) (f:cells ⇒ cells) { f a }) t ((fun (a:cells) { put a 0u64 3u64 }) :: (fun (a:cells) { put a 1u64 4u64 }) :: [])) }
// A function that gives a function, which keeps the array.
val counter : cells ⇒ uint64 ⇒ uint64 ⇒ cells = fun t { let u = put t 0u64 60u64; fun i { let v = put u i 61u64; fun x { put v 1u64 (x + get u 1u64) } } }
val kept : {} ⇒ {} = fun _ { let t = new 3u64; let f = counter t; let g = f 0u64; both (g 1u64) (f 2u64 1u64) t; both (g 5u64) (g 6u64) t }
val main : {} =
  twice {}; two_then_one {}; given {}; choices {}; in_list {}; in_record {}; folded {}; kept {}
