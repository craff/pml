// A thread that waits in C while another one allocates: its heaps are collected without it.
include lib.int32
include lib.nat
include lib.bool
include lib.list

#if windows
extern "windows.h" val pause : ∀ms∈int32, {} ⇒ꜝ int32 = "({ Sleep((DWORD)ms); 0; })"
#else
extern "poll.h" val pause : ∀ms∈int32, {} ⇒ꜝ int32 = "poll(0, 0, ms)"
#endif

val rec range : nat ⇒ list⟨nat⟩ = fun n { case n { 0 → [] | S[p] → n :: range p } }
val rec sum : list⟨nat⟩ ⇒ nat ⇒ nat = fun l acc { case l { [] → acc | x::l → sum l ((x + acc) % 7) } }
val rec work : nat ⇒ nat ⇒ nat = fun n acc { case n { 0 → acc | S[p] → work p (sum (range 100) acc) } }

// [l] and [k] are used after each pause.
val rec pauses : nat ⇒ list⟨nat⟩ ⇒ nat ⇒ꜝ nat = fun n l acc {
  case n {
    0    → sum l acc
    S[p] →
      let k = range 100; let _ = pause 3i32 {}; let l : list⟨nat⟩ = n :: l;
      pauses p l (sum k acc) } }
close range sum work pauses
val test : nat ⇒ꜝ {} = fun n {
  let t = parallel { work (100 * 20) n };
  let r = pauses 50 (range 100) 0;
  let w = work (100 * 20) (n + 1);
  let v = force t;
  let ok = r ≤ 0 && 0 ≤ r && v ≤ 2 && 2 ≤ v && w ≤ 3 && 3 ≤ w;
  if ok { print "ok\n" } else { print "failed\n" } }
close test
val main : {} = test 1
