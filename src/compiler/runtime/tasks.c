/* {5 Parallel lazy values} */

char *pml_run(char *hp, val code, val env);

/* A new task, that any thread can take. */
static inline void spawn(val v) {
  if (world.nb == 1) return;
  if (events) is_parallel((word)F(v)[0], 1);
  long n = self.last;
  if (n - __atomic_load_n(&self.first, __ATOMIC_ACQUIRE) >= TASKS) return;
  self.tasks[n & (TASKS - 1)] = v;
  __atomic_store_n(&self.last, n + 1, __ATOMIC_SEQ_CST);
  if (__atomic_load_n(&world.hungry, __ATOMIC_SEQ_CST)) {
    pthread_mutex_lock(&world.mutex);
    wake_one();
    pthread_mutex_unlock(&world.mutex);
  }
}

/* Only one fiber computes a lazy value. */
static inline int take_task(val v) {
  if (world.nb == 1) return 1;
  val u;
  int mine = 0;
  do {
    val old = UNIT;
    u = resolve(v);
    if (!CAS(F(u) + 1, &old, RUNNING(self.run->id))
        && !(mine && WAITED(old) == WAITED(RUNNING(self.run->id)))) {
      if (mine) notify(RUNNING(self.run->id)); /* another thread has taken the copy */
      return 0;
    }
    mine = 1;
    FENCE();
  } while (resolve(v) != u);
  self.stolen = UNIT;
  if (events) start_task((word)F(u)[0]);
  long n = self.last - 1;
  if (self.tasks[n & (TASKS - 1)] == v && n >= LOAD(&self.first)) SET(&self.last, n);
  return 1;
}

/* The oldest task of [t]. During a private collection, only the tasks of the major heap
   can be taken. The next functions are called with the mutex. */
static val steal(thread *t) {
  while (t->first < __atomic_load_n(&t->last, __ATOMIC_SEQ_CST)) {
    val v = t->tasks[t->first & (TASKS - 1)];
    if (v && foreign(v) && !hold(heap_of(v))) break;
    SET(&t->first, t->first + 1);
    if (v && STATE(resolve(v)) == UNIT) return v;
  }
  return UNIT;
}

/* The oldest tasks are taken first: a task may need the ones created before it, and wait
   for them. This thread looks for its own ones, then for those of the thread that
   computes what this fiber needs. */
static val find_task(void) {
  fiber *f = self.run->runner;
  val v = steal(&self);
  if (!v && f) v = steal(f->thread);
  self.victim++;
  for (int i = 0; !v && i < world.nb; i++)
    v = steal(world.threads[(self.victim + i) % world.nb]);
  return v;
}

/* Save the registers and the stack pointer in [*from], and continue from [to]. */
void pml_switch(void **from, void *to);
#if defined(__x86_64__)
#define SAVED 8               /* words in a new stack, which must be aligned */
#define RETURN 6              /* position of the return address */
__asm__(".text\n.globl " NAME("pml_switch") "\n" NAME("pml_switch") ":\n"
        "push %rbp\npush %rbx\npush %r12\npush %r13\npush %r14\npush %r15\n"
        "mov %rsp, (%rdi)\nmov %rsi, %rsp\n"
        "pop %r15\npop %r14\npop %r13\npop %r12\npop %rbx\npop %rbp\nret\n");
#else
#define SAVED 20
#define RETURN 1
__asm__(".text\n.globl " NAME("pml_switch") "\n" NAME("pml_switch") ":\n"
        "sub sp, sp, #160\nstp x29, x30, [sp]\n"
        "stp x19, x20, [sp, #16]\nstp x21, x22, [sp, #32]\n"
        "stp x23, x24, [sp, #48]\nstp x25, x26, [sp, #64]\nstp x27, x28, [sp, #80]\n"
        "stp d8, d9, [sp, #96]\nstp d10, d11, [sp, #112]\n"
        "stp d12, d13, [sp, #128]\nstp d14, d15, [sp, #144]\n"
        "mov x9, sp\nstr x9, [x0]\nmov sp, x1\n"
        "ldp x19, x20, [sp, #16]\nldp x21, x22, [sp, #32]\n"
        "ldp x23, x24, [sp, #48]\nldp x25, x26, [sp, #64]\nldp x27, x28, [sp, #80]\n"
        "ldp d8, d9, [sp, #96]\nldp d10, d11, [sp, #112]\n"
        "ldp d12, d13, [sp, #128]\nldp d14, d15, [sp, #144]\n"
        "ldp x29, x30, [sp], #160\nret\n");
#endif

static fiber *new_fiber(void) {
  fiber *f = calloc(1, sizeof(fiber));
  if (!f) pml_abort("out of memory");
  f->id = world.nb_fibers;
  f->thread = &self;
  f->seen_sp = f->old_sp = NOWHERE;
  f->link = self.fibers;
  self.fibers = f;
  return world.fibers[world.nb_fibers++] = f;
}

static void work(void);

/* A thread without a task waits a little before it sleeps: it takes much longer to wake it
   up than to compute a small task. */
#define SPINS 2000
#if defined(__x86_64__)
#define RELAX() __builtin_ia32_pause()
#else
#define RELAX() __asm__ volatile("yield")
#endif

/* A fiber that calls [work]. */
static fiber *free_fiber(void) {
  fiber *f = self.unused;
  if (f) { self.unused = f->next; return f; }
  f = new_fiber();
  word *sp = (word *)((char *)reserve(STACK) + STACK) - SAVED;
  sp[RETURN] = (word)work;
  f->sp = sp;
  return f;
}

/* Without the mutex: may this thread find a task or a result? */
static int may_run(void) {
  if (__atomic_load_n(&self.ready, __ATOMIC_ACQUIRE)) return 1;
  if (self.waiting >= gc.max_waiting) return 0;
  THREADS(t) if (!t->private && LOAD(&t->first) < LOAD(&t->last)) return 1;
  return 0;
}

/* Choose what the thread does when a fiber waits, or has finished its task. It returns
   when this fiber has its result, or a new task in [self.stolen]. */
static void schedule(void) {
  fiber *f = self.run, *g;
  int spins = SPINS;
  stop();
  for (;;) {
    if (world.stopping || self.busy) {
      pthread_cond_wait(&world.resume, &world.mutex);
      continue;
    }
    if ((g = self.ready)) {
      if (!(self.ready = g->next)) self.last_ready = &self.ready;
      break;
    }
    if (!spins) {
      /* before the search: see [spawn] */
      self.sleeping = 1;
      __atomic_add_fetch(&world.hungry, 1, __ATOMIC_SEQ_CST);
    }
    if (self.waiting < gc.max_waiting && (self.stolen = find_task())) {
      world.started++;
      g = f->runner ? free_fiber() : f;
      break;
    }
    if (spins) {
      unlock();
      while (--spins && !may_run()) RELAX();
      lock();
      continue;
    }
    trace(self.id, 't');
    while (self.sleeping) pthread_cond_wait(&self.wake, &world.mutex);
    trace(self.id, 'T');
  }
  wake(&self);
  self.stopped = 0;
  world.stopped--;
  if (g == f) return;
  if (!f->runner) {
    f->next = self.unused;
    self.unused = f;
  }
  self.run = g;
  if (events) trace_task();
  pml_switch(&f->sp, g->sp);
}

/* Compute the task [self.stolen], and then other ones. */
static void work(void) {
  for (;;) {
    unlock();
    val v = self.stolen;
    self.hp = pml_run(self.hp, F(v)[0], v);
    self.run->last_frame.pc = 0;
    self.stolen = UNIT;
    lock();
    schedule();
  }
}

/* Wait for the result of a lazy value computed by another fiber. */
static val wait_task(val v) {
  if (v == self.stolen) { self.stolen = UNIT; return UNIT; }
  for (int i = 0; i < 1000; i++) if (is_done(v)) return result(v);
  lock();
  fiber *f = self.run;
  f->root = v;
  val s = await(f);
  if (s != DONE) {
    add_waiter(f, RUNNER(s));
    self.waiting++;
    schedule();
    self.waiting--;
    f->runner = 0;
  }
  unlock();
  return result(f->root);
}

NOINLINE result_hp pml_wait(char *hp) {
  ENTER(hp);
  val v = wait_task(self.run->root);
  self.run->root = UNIT;
  return (result_hp){ self.hp, v };
}
void pml_spawn(val v) { spawn(v); }
int pml_take_task(val v) { return take_task(v); }
