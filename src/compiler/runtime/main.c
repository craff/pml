/* The first heaps of a thread. */
static void init_thread(int id, int threads) {
  self.id = id;
  self.run = new_fiber();
  self.last_ready = &self.ready;
  self.victim = id;
  pthread_cond_init(&self.wake, 0);
  self.size = gc.first_size;
  self.alone = threads == 1;
  self.horizon = NEVER;
  self.static_ = -1;
  if (gc.nb == 2) {
    self.static_ = id * SLOTS;
    heaps.state[self.static_] = USED;
    heaps.horizon[self.static_] = NEVER;
  }
  new_active(&self);
  world.threads[id] = &self;
}

static void *worker(void *arg) {
  int id = (int)(intptr_t)arg;
  self.tasks = calloc(TASKS, sizeof(val));
  pthread_mutex_lock(&world.mutex);
  init_thread(id, 0);
  pthread_cond_signal(&world.all_stopped);
  schedule();
  work();
  return 0;
}

static void start_workers(int n) {
  pthread_mutex_lock(&world.mutex);
  self.tasks = calloc(TASKS, sizeof(val));
  for (int i = 1; i < n; i++) {
    pthread_t id;
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstack(&attr, reserve(STACK), STACK);
    if (pthread_create(&id, &attr, worker, (void *)(intptr_t)i))
      pml_abort("cannot create a thread");
  }
  while (world.stopped < n - 1)
    pthread_cond_wait(&world.all_stopped, &world.mutex);
  world.nb = n;
  pthread_mutex_unlock(&world.mutex);
}

static void stats(void) {
  long minors = 0;
  size_t promoted = 0, allocated = 1, seen = 0, max_minor = 0;
  double time = 0, pause = 0;
  THREADS(t) {
    minors += t->minors;
    promoted += t->promoted;
    allocated += t->allocated;
    seen += t->seen;
    time += t->minor_time;
    if (t->max_minor > max_minor) max_minor = t->max_minor;
    if (t->max_pause > pause) pause = t->max_pause;
  }
  if (gc.max_pause > pause) pause = gc.max_pause;
  fprintf(stderr,
          "minor GC: %ld, %.3fs; major GC: %ld, %.3fs; longest pause: %.2fms\n"
          "allocated: %.1fM words, visited: %.2f%%, promoted: %.2f%%; "
          "greatest minor heap: %zuK\n",
          minors, time, major.cycles, major.time, pause * 1e3, allocated * 1e-6,
          100. * seen / allocated, 100. * promoted / allocated, max_minor >> 10);
  if (gc.wait_time)
    fprintf(stderr, "waiting for the major GC: %.3fs\n", gc.wait_time);
  if (world.nb > 1)
    fprintf(stderr, "threads: %d, stacks: %d, tasks started by them: %ld, "
            "GC of all the threads: %ld\n",
            world.nb, world.nb_fibers, world.started, gc.stops);
}

/* Options in PML_GC, for instance PML_GC=heaps=1,size=256,stats. The sizes are in
   kilobytes. */
static long option(const char *name, long def) {
  const char *s = getenv("PML_GC");
  size_t n = strlen(name);
  while (s && *s) {
    if (!strncmp(s, name, n)) {
      if (s[n] == '=') return atol(s + n + 1);
      if (!s[n] || s[n] == ',') return 1;
    }
    s = strchr(s, ',');
    if (s) s++;
  }
  return def;
}

/* Greatest size of a minor heap, in kilobytes. All the minor heaps of several threads
   must fit in the last cache, which they share. */
static long max_heap(int threads) {
  long max = 8 << 10;
#ifdef _SC_LEVEL3_CACHE_SIZE
  long cache = sysconf(_SC_LEVEL3_CACHE_SIZE) >> 10;
  if (threads > 1 && cache > 0 && cache / (threads * gc.nb) < max)
    max = cache / (threads * gc.nb);
#endif
  return max;
}

/* Recursive functions may need a lot of stack. */
static void pml_init(char **argv) {
  const rlim_t want = STACK;
  struct rlimit r;
  if (!getenv("PML_STACK") && getrlimit(RLIMIT_STACK, &r) == 0
      && r.rlim_cur != RLIM_INFINITY && r.rlim_cur < want) {
    r.rlim_cur = r.rlim_max == RLIM_INFINITY || r.rlim_max > want ? want : r.rlim_max;
    setenv("PML_STACK", "1", 1);
    if (setrlimit(RLIMIT_STACK, &r) == 0) execv("/proc/self/exe", argv);
  }
  gc.nb = option("heaps", 2);
  gc.first_size = option("size", 256) << 10;
  gc.stress = option("stress", 0);
  gc.sync = option("sync", 0);
  gc.dynamic = option("dynamic", 1);
  gc.threshold = option("threshold", 30) * 1e-3;
  gc.min = option("min", 256) << 10;
  gc.max_waiting = option("waiting", 4);
  if (gc.max_waiting < 1) gc.max_waiting = 1;
  if (gc.max_waiting > MAX_WAITING) gc.max_waiting = MAX_WAITING;
  int threads = 1;
#ifdef PARALLEL
  const char *workers = getenv("PML_WORKERS");
  threads = workers ? atoi(workers) : (int)sysconf(_SC_NPROCESSORS_ONLN);
  if (threads < 1) threads = 1;
  if (threads > MAX_THREADS) threads = MAX_THREADS;
#endif
  gc.max = option("max", max_heap(threads)) << 10;
  if (gc.max < gc.min) gc.max = gc.min;
  init_sites();
  heaps.total = threads * SLOTS * REGION;
  heaps.base = reserve(heaps.total);
  init_thread(0, threads);
  fprintf(stderr, "heap %p brk %p stack %p tls %p\n", heaps.base, malloc(100), &threads, &self);
#ifdef PARALLEL
  if (threads > 1) start_workers(threads);
#endif
  if (option("stats", 0)) atexit(stats);
  if (getenv("PML_TRACE")) {
    events = reserve(EVENTS * sizeof(struct event));
    atexit(write_trace);
    trace(0, 'T');
  }
}

NOINLINE void pml_restore(char *hp, val k, val v) {
  ENTER(hp);
  restore(k, v);
}
void pml_add_static(val *p) { add_static(p, sizeof(val)); }

/* The next number of the clock, or null at the beginning. */
static val the_clock;

/* The result is the number of the clock, which is put in its successor
   [s]. This is atomic, because two threads must have different numbers. */
val pml_tick(val zero, val s) {
  if (world.nb > 1 && !IS_ATOMIC(s)) s = promote(s);
  for (;;) {
    val c = LOAD(&the_clock), n = c ? c : zero;
    if (!IS_ATOMIC(s)) SET(F(s), n);
    if (CAS(&the_clock, &c, s)) return n;
  }
}

void pml_main(char *hp);
int main(int argc, char **argv) {
  pml_init(argv);
  pml_add_static(&the_clock);
  pml_main(self.hp);
  exit(0);
}
