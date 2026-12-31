// The state of the scheduler of lib/tasks.pml, which is changed by pure functions: no task is lost.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.buckets

// What a task says to the scheduler. [rest] is the end of the task, which gets the scheduler. For a task that waits,
// [closed] is the same end when another task closes what it waits for.
type rec step = [ Done
                ; Fork of { task : (step →ꜝ {}) →ꜝ {} ; rest : (step →ꜝ {}) →ꜝ {} }
                ; Wait of { number : uint64 ; waiter : { rest : (step →ꜝ {}) →ꜝ {} ; closed : (step →ꜝ {}) →ꜝ {} } }
                ; Close of { numbers : list⟨uint64⟩ ; rest : (step →ꜝ {}) →ꜝ {} } ]
type out = step →ꜝ {}
type task = out →ꜝ {}
type waiter = { rest : task ; closed : task }

//// State ////////////////////////////////////////////////////////////////////

// The tasks that can continue, and the ones that wait for a number: there may be several of them.
type state = { ready : list⟨task⟩ ; waiting : buckets⟨waiter⟩ }

val add_ready : task ⇒ state ⇒ state = fun t w { { ready = t :: w.ready, waiting = w.waiting } }
val rec resume : bool ⇒ list⟨waiter⟩ ⇒ list⟨task⟩ ⇒ list⟨task⟩ = fun closed l ready {
  case l {
    []     → ready
    t :: l → let t : task = if closed { t.closed } else { t.rest }; resume closed l (t :: ready) } }

// The tasks that wait for this number are ready.
val wake : bool ⇒ uint64 ⇒ state ⇒ state = fun closed n w {
  { ready = resume closed (find w.waiting 0u64 n) w.ready, waiting = remove w.waiting 0u64 n } }
val rec wake_all : bool ⇒ list⟨uint64⟩ ⇒ state ⇒ state = fun closed l w {
  case l { [] → w | n :: l → wake_all closed l (wake closed n w) } }

// The state after a step of a task.
val next : step ⇒ state ⇒ state = fun s w {
  case s {
    Done     → w
    Fork[f]  → add_ready f.task (add_ready f.rest w)
    Wait[r]  → { ready = w.ready, waiting = insert w.waiting 0u64 r.number r.waiter }
    Close[c] → add_ready c.rest (wake_all true c.numbers w) } }

//// No task is lost //////////////////////////////////////////////////////////

val total : state ⇒ nat = fun w { length w.ready +ₙ size w.waiting }
// The number of tasks that a step gives: the end of the one that was executed, and the new one.
val given : step ⇒ nat = fun s { case s { Done → 0 | Fork[_] → 2 | Wait[_] → 1 | Close[_] → 1 } }

val ready_total : ∀t∈task, ∀w∈state, total (add_ready t w) ≡ S[total w] = fun t w {
  let v = add_ready t w; show v.ready ≡ t :: w.ready; qed }
val rec resume_length : ∀closed∈bool, ∀l∈list⟨waiter⟩, ∀r∈list⟨task⟩,
    length (resume closed l r) ≡ length l +ₙ length r = fun closed l r {
  case l {
    []     → qed
    t :: l →
      let t : task = if closed { t.closed } else { t.rest };
      use resume_length closed l (t :: r); use add_n_succ (length l) (length r); qed } }
val wake_total : ∀closed∈bool, ∀n∈uint64, ∀w∈state, total (wake closed n w) ≡ total w = fun closed n w {
  let l = find w.waiting 0u64 n; let s = size (remove w.waiting 0u64 n);
  use resume_length closed l w.ready; use remove_size w.waiting 0u64 n;
  use nat_add_comm (length l) (length w.ready); use nat_add_assoc (length w.ready) (length l) s; qed }
val rec wake_all_total : ∀closed∈bool, ∀l∈list⟨uint64⟩, ∀w∈state, total (wake_all closed l w) ≡ total w = fun closed l w {
  case l {
    []     → qed
    n :: l → let v = wake closed n w; use wake_total closed n w; use wake_all_total closed l v; qed } }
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
      let v = wake_all true c.numbers w; use wake_all_total true c.numbers w; use ready_total c.rest v;
      show next s w ≡ add_ready c.rest v; qed } }

// The scheduler stops when no task is ready, and when none of them waits: then there is no task.
val stop_total : ∀w∈state, w.ready ≡ [] ⇒ is_empty w.waiting ⇒ total w ≡ 0 = fun w h1 h2 {
  use empty_size w.waiting {}; qed }

//// A task is woken up by its number /////////////////////////////////////////

// The tasks that wait for [n], the last one first.
val waiters : state ⇒ uint64 ⇒ list⟨waiter⟩ = fun w n { find w.waiting 0u64 n }
val wait_waiters : ∀r∈{ number : uint64 ; waiter : waiter }, ∀w∈state,
    waiters (next Wait[r] w) r.number ≡ r.waiter :: waiters w r.number = fun r w {
  let u = insert w.waiting 0u64 r.number r.waiter; use insert_find w.waiting 0u64 r.number r.waiter; qed }
val wait_other : ∀r∈{ number : uint64 ; waiter : waiter }, ∀w∈state, ∀m∈uint64, r.number =? m ≡ false ⇒
    waiters (next Wait[r] w) m ≡ waiters w m = fun r w m h {
  let u = insert w.waiting 0u64 r.number r.waiter; use insert_other w.waiting 0u64 r.number m r.waiter {}; qed }
val wake_waiters : ∀closed∈bool, ∀n∈uint64, ∀w∈state,
    (wake closed n w).ready ≡ resume closed (waiters w n) w.ready = fun closed n w {
  let u = remove w.waiting 0u64 n; let l = resume closed (waiters w n) w.ready; qed }
val wake_other : ∀closed∈bool, ∀n m∈uint64, ∀w∈state, n =? m ≡ false ⇒
    waiters (wake closed n w) m ≡ waiters w m = fun closed n m w h {
  let u = remove w.waiting 0u64 n; let l = resume closed (waiters w n) w.ready; use remove_other w.waiting 0u64 n m {}; qed }

//// Progress /////////////////////////////////////////////////////////////////

// Does a task wait for one of these numbers?
val rec is_awaited : list⟨uint64⟩ ⇒ state ⇒ bool = fun l w {
  case l { [] → false | n :: l → case waiters w n { [] → is_awaited l w | _ :: _ → true } } }
val no_task : list⟨task⟩ ⇒ bool = fun l { case l { [] → true | _ :: _ → false } }

val rec resume_some : ∀closed∈bool, ∀l∈list⟨waiter⟩, ∀r∈list⟨task⟩, no_task r ≡ false ⇒
    no_task (resume closed l r) ≡ false = fun closed l r h {
  case l {
    []     → qed
    t :: l → let t : task = if closed { t.closed } else { t.rest }; use resume_some closed l (t :: r) {}; qed } }
val wake_some : ∀closed∈bool, ∀n∈uint64, ∀w∈state, no_task w.ready ≡ false ⇒
    no_task (wake closed n w).ready ≡ false = fun closed n w h {
  let l = waiters w n; use wake_waiters closed n w; use resume_some closed l w.ready {}; qed }
val rec wake_all_some : ∀closed∈bool, ∀l∈list⟨uint64⟩, ∀w∈state, no_task w.ready ≡ false ⇒
    no_task (wake_all closed l w).ready ≡ false = fun closed l w h {
  case l {
    []     → qed
    n :: l → let v = wake closed n w; use wake_some closed n w {}; use wake_all_some closed l v {}; qed } }

val rec empty_wake : ∀closed∈bool, ∀n∈uint64, ∀w∈state, ∀l∈list⟨uint64⟩, waiters w n ≡ [] ⇒
    is_awaited l (wake closed n w) ≡ is_awaited l w = fun closed n w l h {
  let v = wake closed n w; use remove_find w.waiting 0u64 n;
  case l {
    []     → qed
    m :: l →
      use empty_wake closed n w l {};
      if n =? m { use eq_equal n m {}; qed } else { use wake_other closed n m w {}; case waiters w m { [] → qed | _ :: _ → qed } } } }

// If a task waits for one of these numbers, then a task is ready after they are woken up.
val rec awaited_ready : ∀closed∈bool, ∀l∈list⟨uint64⟩, ∀w∈state, is_awaited l w ⇒
    no_task (wake_all closed l w).ready ≡ false = fun closed l w h {
  case l {
    []     → ✂
    n :: l →
      let v = wake closed n w; use wake_waiters closed n w;
      case waiters w n {
        []     → use empty_wake closed n w l {}; use awaited_ready closed l v {}; qed
        t :: r →
          let t : task = if closed { t.closed } else { t.rest };
          use resume_some closed r (t :: w.ready) {}; use wake_all_some closed l v {}; qed } } }

close add_ready wake wake_all next total given waiters is_awaited
