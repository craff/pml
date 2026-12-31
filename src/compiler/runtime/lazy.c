/* {5 Lazy values} */

/* State of a lazy block. It is computed by the fiber [id], and other ones may wait for
   the result. */
#define DONE ATOM(1)
#define RUNNING(id) ATOM(2 + 2 * (id))
#define WAITED(s) ((val)((word)(s) | 2))
#define RUNNER(s) (world.fibers[((word)(s) >> 2) - 1])
#define IS_WAITED(s) ((s) == WAITED(s) && (s) != DONE)
#define STATE(v) LOAD(F(v) + 1)

/* The thread that owns a block may have copied it. All the threads must change the
   same lazy value: a change is done in the block, and then in its copy if there is
   one. The thread that copies does the converse. */
static inline val resolve(val v) {
  word w = LOAD(&W(v));
  return w & 1 ? v : NEW(w);
}

/* The lazy value that [f] waits for: its state is changed to say it. Called with the
   mutex. */
static val await(fiber *f) {
  for (;;) {
    val u = resolve(LOAD(&f->root)), s = STATE(u);
    if (s == DONE) return s;
    if (!s) { sched_yield(); continue; } /* its new state is not known yet */
    if (!IS_WAITED(s) && !CAS(F(u) + 1, &s, WAITED(s))) continue;
    FENCE();
    if (resolve(LOAD(&f->root)) == u) return s;
  }
}

/* Called with the mutex, as the next one. */
static void wake(thread *t) {
  if (!t->sleeping) return;
  t->sleeping = 0;
  __atomic_sub_fetch(&world.hungry, 1, __ATOMIC_SEQ_CST);
  pthread_cond_signal(&t->wake);
}

static void wake_one(void) {
  THREADS(t) if (t->sleeping) { wake(t); return; }
}

static void add_waiter(fiber *f, fiber *runner) {
  f->runner = runner;
  f->next = runner->waiters;
  runner->waiters = f;
}

/* A lazy value is not computed any more by its runner, and [s] was its state. */
static void notify(val s) {
  lock();
  for (fiber **p = &RUNNER(s)->waiters, *f; (f = *p);) {
    val new = await(f);
    if (new != DONE && RUNNER(new) == RUNNER(s)) { p = &f->next; continue; }
    *p = f->next;
    if (new != DONE) { add_waiter(f, RUNNER(new)); continue; }
    f->next = 0;
    *f->thread->last_ready = f;
    f->thread->last_ready = &f->next;
    wake(f->thread);
  }
  unlock();
}

/* The lazy value [v] may have changed while it was copied in [c]. */
static void transfer(val v, val c) {
  val s = STATE(v), old = STATE(c);
  for (;;) {
    val new;
    if (old == DONE && IS_WAITED(s)) notify(s);
    if (old == DONE || old == s || !s) return;
    if (s == DONE) {
      SET(F(c) + 2, LOAD(F(v) + 2));
      new = DONE;
    } else if (!old) new = s;
    else if (IS_WAITED(s) && !IS_WAITED(old)) new = WAITED(old);
    else return;
    if (CAS(F(c) + 1, &old, new)) {
      if (new == DONE && IS_WAITED(old)) notify(old);
      return;
    }
  }
}
