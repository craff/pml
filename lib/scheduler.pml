// The state of the scheduler of lib/tasks.pml, which is changed by pure functions: no task is lost.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.buckets
include lib.array
include lib.uint8

// Why a task that was waiting continues: what it waits for came, another task closed it, or it is too late.
type reason = [ Came ; Closed ; Late ]

type buffer = array⟨uint64,uint8⟩

// What a task says to the scheduler. [rest] is the end of the task, which gets the scheduler, and for a task that waits
// the reason too. A task waits until the time [until]. The string goes with the scheduler from task to task: it is the
// buffer where they read. So does the boolean: it is true when the tasks should end.
type rec step = [ Done
                ; Fork of { task : (step → bool → buffer →ꜝ ∀x:ο, x) → bool → buffer →ꜝ ∀x:ο, x
                          ; rest : (step → bool → buffer →ꜝ ∀x:ο, x) → bool → buffer →ꜝ ∀x:ο, x }
                ; Wait of { number : uint64
                          ; waiter : { rest : reason → (step → bool → buffer →ꜝ ∀x:ο, x) → bool → buffer →ꜝ ∀x:ο, x ; until : uint64 } }
                ; Close of { numbers : list⟨uint64⟩ ; rest : (step → bool → buffer →ꜝ ∀x:ο, x) → bool → buffer →ꜝ ∀x:ο, x }
                ; Retry of (step → bool → buffer →ꜝ ∀x:ο, x) → bool → buffer →ꜝ ∀x:ο, x ]
type back = step → bool → buffer →ꜝ ∀x:ο, x
type task = back → bool → buffer →ꜝ ∀x:ο, x
type waiter = { rest : reason → task ; until : uint64 }
val never : uint64 = 18446744073709551615u64

//// State ////////////////////////////////////////////////////////////////////

// The tasks that can continue, and the ones that wait for a number: there may be several of them. None of them must be
// resumed because of the time before [soon].
type state = { ready : list⟨task⟩ ; waiting : buckets⟨waiter⟩ ; soon : uint64 }
val start_state : task ⇒ state = fun t { { ready = t :: [], waiting = empty, soon = never } }

val add_ready : task ⇒ state ⇒ state = fun t w { { w with ready = t :: w.ready } }
// With [Again], or [Time[now]], a task that can still wait believes that what it waits for came: it will wait again.
type signal = [ Number ; End ; Again ; Time of uint64 ]
val reason_for : signal ⇒ waiter ⇒ reason = fun e t {
  case e { Number → Came | End → Closed | Again → Came | Time[now] → if t.until ≤ now { Late } else { Came } } }
val resumed : signal ⇒ waiter ⇒ task = fun e t { fun back closing buffer { t.rest (reason_for e t) back closing buffer } }
val rec resume : signal ⇒ list⟨waiter⟩ ⇒ list⟨task⟩ ⇒ list⟨task⟩ = fun e l ready {
  case l { [] → ready | t :: l → let t : task = resumed e t; resume e l (t :: ready) } }

// The tasks that wait for this number are ready.
val wake : signal ⇒ uint64 ⇒ state ⇒ state = fun e n w {
  { w with ready = resume e (find w.waiting 0u64 n) w.ready, waiting = remove w.waiting 0u64 n } }
val rec wake_all : signal ⇒ list⟨uint64⟩ ⇒ state ⇒ state = fun e l w {
  case l { [] → w | n :: l → wake_all e l (wake e n w) } }

//// Time ////////////////////////////////////////////////////////////////////

val min64 : uint64 ⇒ uint64 ⇒ uint64 = fun a b { if a ≤ b { a } else { b } }
val rec earliest : list⟨waiter⟩ ⇒ uint64 ⇒ uint64 = fun l m { case l { [] → m | t :: l → earliest l (min64 t.until m) } }
// The numbers for which a task has waited too long.
val late_numbers : uint64 ⇒ state ⇒ list⟨uint64⟩ = fun now w {
  fold_buckets (fun acc n l { if earliest l never ≤ now { n :: acc } else { acc } }) [] w.waiting }
val expire : uint64 ⇒ state ⇒ state = fun now w {
  let v = wake_all Time[now] (late_numbers now w) w;
  { v with soon = fold_buckets (fun m _ l { earliest l m }) never v.waiting } }

// All the tasks that wait believe that what they wait for came.
val retry_list : list⟨task⟩ ⇒ uint64 ⇒ list⟨waiter⟩ ⇒ list⟨task⟩ = fun ready _ l { resume Again l ready }
val retry : state ⇒ state = fun w {
  { ready = fold_buckets retry_list w.ready w.waiting, waiting = empty, soon = never } }

// The state after a step of a task.
val next : step ⇒ state ⇒ state = fun s w {
  case s {
    Done     → w
    Fork[f]  → add_ready f.task (add_ready f.rest w)
    Wait[r]  → { w with waiting = insert w.waiting 0u64 r.number r.waiter, soon = min64 w.soon r.waiter.until }
    Close[c] → add_ready c.rest (wake_all End c.numbers w)
    Retry[t] → add_ready t (retry w) } }

//// No task is lost //////////////////////////////////////////////////////////

val total : state ⇒ nat = fun w { length w.ready +ₙ size w.waiting }
// The number of tasks that a step gives: the end of the one that was executed, and the new one.
val given : step ⇒ nat = fun s { case s { Done → 0 | Fork[_] → 2 | Wait[_] → 1 | Close[_] → 1 | Retry[_] → 1 } }

val ready_total : ∀t∈task, ∀w∈state, total (add_ready t w) ≡ S[total w] = fun t w {
  let v = add_ready t w; show v.ready ≡ t :: w.ready; qed }
val rec resume_length : ∀e∈signal, ∀l∈list⟨waiter⟩, ∀r∈list⟨task⟩,
    length (resume e l r) ≡ length l +ₙ length r = fun e l r {
  case l {
    []     → qed
    t :: l →
      let t : task = resumed e t;
      use resume_length e l (t :: r); use add_n_succ (length l) (length r); qed } }
val wake_total : ∀e∈signal, ∀n∈uint64, ∀w∈state, total (wake e n w) ≡ total w = fun e n w {
  let l = find w.waiting 0u64 n; let s = size (remove w.waiting 0u64 n);
  use resume_length e l w.ready; use remove_size w.waiting 0u64 n;
  use nat_add_comm (length l) (length w.ready); use nat_add_assoc (length w.ready) (length l) s; qed }
val rec wake_all_total : ∀e∈signal, ∀l∈list⟨uint64⟩, ∀w∈state, total (wake_all e l w) ≡ total w = fun e l w {
  case l {
    []     → qed
    n :: l → let v = wake e n w; use wake_total e n w; use wake_all_total e l v; qed } }
// After [retry], all the tasks are ready.
val rec leaf_retry : ∀b∈list⟨bucket⟨waiter⟩⟩, ∀r∈list⟨task⟩,
    length (fold_leaf retry_list r b) ≡ leaf_size b +ₙ length r = fun b r {
  case b {
    []     → qed
    c :: b →
      let n = length c.data; let m = leaf_size b; let s = resume Again c.data r;
      use resume_length Again c.data r; use leaf_retry b s; use add_swap m n (length r); use nat_add_assoc n m (length r); qed } }
val rec buckets_retry : ∀b∈buckets⟨waiter⟩, ∀r∈list⟨task⟩,
    length (fold_buckets retry_list r b) ≡ size b +ₙ length r = fun b r {
  case b {
    Leaf[l] → leaf_retry l r
    Node[t] →
      let s = fold_buckets retry_list r t.even; let n = size t.even; let m = size t.odd;
      use buckets_retry t.even r; use buckets_retry t.odd s;
      use add_swap m n (length r); use nat_add_assoc n m (length r); qed } }
val retry_total : ∀w∈state, total (retry w) ≡ total w = fun w {
  let n = length (retry w).ready; use buckets_retry w.waiting w.ready; use add_n_zero n;
  use nat_add_comm (length w.ready) (size w.waiting); qed }
val retry_waiting : ∀w∈state, (retry w).waiting ≡ empty = fun w { qed }

val next_total : ∀s∈step, ∀w∈state, total (next s w) ≡ given s +ₙ total w = fun s w {
  let n = total w;
  case s {
    Done     → qed
    Fork[f]  →
      let v = add_ready f.rest w; use ready_total f.rest w; use ready_total f.task v;
      show next s w ≡ add_ready f.task v; qed
    Wait[r]  →
      let u = insert w.waiting 0u64 r.number r.waiter; use insert_size w.waiting 0u64 r.number r.waiter;
      use add_n_succ (length w.ready) (size w.waiting); qed
    Close[c] →
      let v = wake_all End c.numbers w; use wake_all_total End c.numbers w; use ready_total c.rest v;
      show next s w ≡ add_ready c.rest v; qed
    Retry[t] →
      let v = retry w; use retry_total w; use ready_total t v;
      show next s w ≡ add_ready t v; qed } }

val expire_total : ∀now∈uint64, ∀w∈state, total (expire now w) ≡ total w = fun now w {
  let l = late_numbers now w; let v = wake_all Time[now] l w; use wake_all_total Time[now] l w; qed }

// The scheduler stops when no task is ready, and when none of them waits: then there is no task.
val stop_total : ∀w∈state, w.ready ≡ [] ⇒ is_empty w.waiting ⇒ total w ≡ 0 = fun w h1 h2 {
  use empty_size w.waiting {}; qed }

//// A task is woken up by its number /////////////////////////////////////////

// The tasks that wait for [n], the last one first.
val waiters : state ⇒ uint64 ⇒ list⟨waiter⟩ = fun w n { find w.waiting 0u64 n }
val wait_waiters : ∀r∈{ number : uint64 ; waiter : waiter }, ∀w∈state,
    waiters (next Wait[r] w) r.number ≡ r.waiter :: waiters w r.number = fun r w {
  let u = insert w.waiting 0u64 r.number r.waiter; use insert_find w.waiting 0u64 r.number r.waiter; qed }
val wait_other : ∀r∈{ number : uint64 ; waiter : waiter }, ∀w∈state, ∀m∈uint64, ¬ r.number =? m ⇒
    waiters (next Wait[r] w) m ≡ waiters w m = fun r w m h {
  let u = insert w.waiting 0u64 r.number r.waiter; use insert_other w.waiting 0u64 r.number m r.waiter {}; qed }
val wake_waiters : ∀e∈signal, ∀n∈uint64, ∀w∈state,
    (wake e n w).ready ≡ resume e (waiters w n) w.ready = fun e n w {
  let u = remove w.waiting 0u64 n; let l = resume e (waiters w n) w.ready; qed }
val wake_other : ∀e∈signal, ∀n m∈uint64, ∀w∈state, ¬ n =? m ⇒
    waiters (wake e n w) m ≡ waiters w m = fun e n m w h {
  let u = remove w.waiting 0u64 n; let l = resume e (waiters w n) w.ready; use remove_other w.waiting 0u64 n m {}; qed }

//// Progress /////////////////////////////////////////////////////////////////

// Does a task wait for one of these numbers?
val rec is_awaited : list⟨uint64⟩ ⇒ state ⇒ bool = fun l w {
  case l { [] → false | n :: l → case waiters w n { [] → is_awaited l w | _ :: _ → true } } }
val no_task : list⟨task⟩ ⇒ bool = fun l { case l { [] → true | _ :: _ → false } }

val rec resume_some : ∀e∈signal, ∀l∈list⟨waiter⟩, ∀r∈list⟨task⟩, ¬ no_task r ⇒
    ¬ no_task (resume e l r) = fun e l r h {
  case l {
    []     → qed
    t :: l → let t : task = resumed e t; use resume_some e l (t :: r) {}; qed } }
val wake_some : ∀e∈signal, ∀n∈uint64, ∀w∈state, ¬ no_task w.ready ⇒
    ¬ no_task (wake e n w).ready = fun e n w h {
  let l = waiters w n; use wake_waiters e n w; use resume_some e l w.ready {}; qed }
val rec wake_all_some : ∀e∈signal, ∀l∈list⟨uint64⟩, ∀w∈state, ¬ no_task w.ready ⇒
    ¬ no_task (wake_all e l w).ready = fun e l w h {
  case l {
    []     → qed
    n :: l → let v = wake e n w; use wake_some e n w {}; use wake_all_some e l v {}; qed } }

val rec empty_wake : ∀e∈signal, ∀n∈uint64, ∀w∈state, ∀l∈list⟨uint64⟩, waiters w n ≡ [] ⇒
    is_awaited l (wake e n w) ≡ is_awaited l w = fun e n w l h {
  let v = wake e n w; use remove_find w.waiting 0u64 n;
  case l {
    []     → qed
    m :: l →
      use empty_wake e n w l {};
      if n =? m { use eq_equal n m {}; qed } else { use wake_other e n m w {}; case waiters w m { [] → qed | _ :: _ → qed } } } }

// If a task waits for one of these numbers, then a task is ready after they are woken up.
val rec awaited_ready : ∀e∈signal, ∀l∈list⟨uint64⟩, ∀w∈state, is_awaited l w ⇒
    ¬ no_task (wake_all e l w).ready = fun e l w h {
  case l {
    []     → ✂
    n :: l →
      let v = wake e n w; use wake_waiters e n w;
      case waiters w n {
        []     → use empty_wake e n w l {}; use awaited_ready e l v {}; qed
        t :: r →
          let t : task = resumed e t;
          use resume_some e r (t :: w.ready) {}; use wake_all_some e l v {}; qed } } }

close add_ready wake wake_all next total given waiters is_awaited
