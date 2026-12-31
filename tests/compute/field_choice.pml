// LLVM chooses between the addresses of two fields, and reads after: with a collection in the meantime, the
// address of the field was taken for the one of a block. The tasks wait for numbers, and all of them come.
include lib.nat
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_rec
include lib.buckets
include lib.scheduler

val await : out → uint64 →ꜝ out = fun out n {
  save k { let rest : task = fun o { restore k o };
           out Wait[{ number = n, waiter = { rest = rest, closed = rest } }]; out } }
val fork : out → task →ꜝ out = fun out t { save k { out Fork[{ task = t, rest = fun o { restore k o } }]; out } }
val start : task →ꜝ step = fun t { save k { t (fun s { restore k s }); Done } }

val rec numbers : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ list⟨uint64⟩ = fun k n {
  case k { 0u64 → n :: [] | k + 1u64 → k.int :: numbers k n } }
val rec wait_for : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ state →ꜝ list⟨uint64⟩ = fun k n w {
  let l = numbers (sized 3u64) n;
  if is_awaited l w { l } else { case k { 0u64 → [] | k + 1u64 → wait_for k (n + 1u64) w } } }
val rec run_from : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ state →ꜝ {} = fun k n w {
  case k {
    0u64     → print "too long\n"
    k + 1u64 →
      case w.ready {
        t :: ready → let s = start t; run_from k n (next s { w with ready })
        []         → if is_empty w.waiting { print "end\n" } else {
                     let l = wait_for (sized 1000u64) n w; run_from k (n + 1u64) (wake_all false l w) } } } }

val rec client : nat ⇒ out → uint64 →ꜝ out = fun k out n {
  case k { 0 → print "ok\n"; out | S[k] → let out = await out n; client k out (n + 100u64) } }
val rec clients : ∀o, sized64⟨o⟩ ⇒ out →ꜝ out = fun k out {
  case k {
    0u64     → out
    k + 1u64 → let n = k.int; let out = fork out (fun out { let out = client 2 out n; out Done }); clients k out } }
val main : {} = delim { run_from (sized 10000u64) 0u64
                          { ready = (fun out { let out = clients (sized 20u64) out; out Done }) :: [], waiting = empty } }
