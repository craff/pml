// LLVM chooses between the addresses of two fields, and reads after: with a collection in the meantime, the
// address of the field was taken for the one of a block. The tasks wait for numbers, and all of them come.
include lib.nat
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_rec
include lib.uint8
include lib.array
include lib.buckets
include lib.scheduler

type out = { back : back ; buffer : buffer ; closing : bool }
val await : out → uint64 →ꜝ out = fun out n {
  save k { let rest : reason → task = fun r o c b { restore k { back = o, buffer = b, closing = c } };
           out.back Wait[{ number = n, waiter = { rest = rest, until = never } }] out.closing out.buffer } }
val fork : out → (out →ꜝ ∀x:ο, x) →ꜝ out = fun out t {
  save k { let first : task = fun o c b { t { back = o, buffer = b, closing = c } }; let rest : task = fun o c b { restore k { back = o, buffer = b, closing = c } };
           out.back Fork[{ task = first, rest = rest }] out.closing out.buffer } }
val finish : out →ꜝ ∀x:ο, x = fun out { out.back Done out.closing out.buffer }
val start : task → bool → buffer →ꜝ { step : step ; buffer : buffer ; closing : bool } = fun t c b {
  save k { t (fun s c b { restore k { step = s, buffer = b, closing = c } }) c b } }

val rec numbers : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ list⟨uint64⟩ = fun k n {
  case k { 0u64 → n :: [] | k + 1u64 → k.int :: numbers k n } }
val rec wait_for : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ state →ꜝ list⟨uint64⟩ = fun k n w {
  let l = numbers (sized 3u64) n;
  if is_awaited l w { l } else { case k { 0u64 → [] | k + 1u64 → wait_for k (n + 1u64) w } } }
val rec run_from : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ state → buffer → bool →ꜝ {} = fun k n w b c {
  case k {
    0u64     → print "too long\n"
    k + 1u64 →
      case w.ready {
        t :: ready → let r = start t c b; run_from k n (next r.step { w with ready }) r.buffer r.closing
        []         → if is_empty w.waiting { print "end\n" } else {
                     let l = wait_for (sized 1000u64) n w; run_from k (n + 1u64) (wake_all Number l w) b c } } } }

val rec client : nat ⇒ out → uint64 →ꜝ out = fun k out n {
  case k { 0 → print "ok\n"; out | S[k] → let out = await out n; client k out (n + 100u64) } }
val rec clients : ∀o, sized64⟨o⟩ ⇒ out →ꜝ out = fun k out {
  case k {
    0u64     → out
    k + 1u64 → let n = k.int; let out = fork out (fun out { let out = client 2 out n; finish out }); clients k out } }
val first : task = fun o c b { let out = clients (sized 20u64) { back = o, buffer = b, closing = c }; finish out }
val main : {} = delim { run_from (sized 10000u64) 0u64
                          (start_state first) [| 0u8 |] false }
