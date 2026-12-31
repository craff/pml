/* {5 Major GC} */

/* Visit all that can be reached from [major.todo] and [major.shaded]. A block of a
   minor heap has been visited by the first collection, or is more recent. */
static void mark_all(void) {
  stack shaded = {0};
  for (;;) {
    while (major.todo.nb) {
      val v = (val)major.todo.data[--major.todo.nb];
      word w = LOAD(&W(v));
      if (KIND(w) == CONT) mark_cont(v);
      else if (KIND(w) == ARRAY) {
        if (HAS_VALUES(w))
          for (size_t i = START(w); i < WSIZE(w); i++) mark(LOAD(F(v) + i));
      }
      else {
        for (size_t i = FIRST(w); i < LAST(w); i++) mark(LOAD(F(v) + i));
        size_t i = LAST(w);
        for (word m = MASK(w); m; m >>= 1, i++) if (m & 1) mark(LOAD(F(v) + i));
      }
    }
    pthread_mutex_lock(&major.mutex);
    stack s = major.shaded;
    major.shaded = shaded;
    shaded = s;
    if (!s.nb) SET(&major.phase, SWEEPING);
    pthread_mutex_unlock(&major.mutex);
    if (!s.nb) break;
    for (size_t i = 0; i < s.nb; i++) mark((val)s.data[i]);
    shaded.nb = 0;
  }
  free(shaded.data);
}

/* Is it a dead block? The free blocks are already in a list. */
static inline int is_dead(word w) { return (w & 1) && (w & COLOR) != major.color; }

/* Give the free blocks of some pages. */
static void give(size_t n, word *first, word *last) {
  if (!first) return;
  pthread_mutex_lock(&major.mutex);
  last[0] = (word)major.free[n];
  major.free[n] = first;
  pthread_mutex_unlock(&major.mutex);
}

/* The program can allocate in the pages at the same time. */
static void sweep(void) {
  size_t freed = 0;
  for (size_t n = 2; n < CLASSES; n++) {
    pthread_mutex_lock(&major.mutex);
    page *p = major.pages[n];
    pthread_mutex_unlock(&major.mutex);
    word *first = 0, *last = 0;
    for (int k = 0; p; p = p->next) {
      word *list = 0;
      for (int64_t i = (PAGE - sizeof(page)) / sizeof(word) / n - 1; i >= 0; i--) {
        word *c = p->cells + i * n;
        if (!is_dead(LOAD(c))) continue;
        if (gc.stress || GC_TEST) memset(c + 1, 0xaa, (n - 1) * sizeof(word));
        c[1] = (word)list;
        SET(c, 0);
        list = c;
        freed += n;
      }
      if (!list) continue;
      if (last) last[0] = (word)list; else first = list;
      last = list;
      if (++k % 64 == 0) { give(n, first, last); first = last = 0; }
    }
    give(n, first, last);
  }
  pthread_mutex_lock(&major.mutex);
  big *bigs = major.bigs, **end = &bigs;
  major.bigs = 0;
  pthread_mutex_unlock(&major.mutex);
  while (*end) {
    big *b = *end;
    if (is_dead(LOAD(b->cells))) {
      freed += b->size;
      *end = b->next;
      free(b);
    } else end = &b->next;
  }
  pthread_mutex_lock(&major.mutex);
  *end = major.bigs;
  major.bigs = bigs;
  pthread_mutex_unlock(&major.mutex);
  major.last = __atomic_sub_fetch(&major.used, freed, __ATOMIC_SEQ_CST);
}

static void major_cycle(void) {
  double start = now();
  trace(-1, 'M');
  mark_all();
  sweep();
  trace(-1, 'm');
  major.cycles++;
  major.time += now() - start;
}

/* The thread of the major GC. It must not use [self]. */
static void *major_thread(void *arg) {
  for (;;) {
    pthread_mutex_lock(&major.mutex);
    while (LOAD(&major.phase) != MARKING) pthread_cond_wait(&major.wake, &major.mutex);
    pthread_mutex_unlock(&major.mutex);
    major_cycle();
    pthread_mutex_lock(&world.mutex);
    SET(&major.phase, IDLE);
    pthread_cond_broadcast(&world.resume);
    pthread_mutex_unlock(&world.mutex);
  }
  return arg;
}

/* A cycle starts with a collection of the minor heaps of all the threads, which are
   stopped: it marks all the blocks of the major heap that it finds. */
static void start_snapshot(void) {
  major.color ^= COLOR;
  gc.snapshot = 1;
}

static void end_snapshot(void) {
  THREADS(t) {
    for (size_t i = 0; i < t->grey.nb; i++) mark((val)t->grey.data[i]);
    for (size_t i = 0; i < t->fields.nb; i += 2) mark((val)t->fields.data[i]);
    for (size_t i = 0; i < t->lazys.nb; i++) mark(F(t->lazys.data[i])[2]);
  }
  for (size_t i = 0; i < gc.statics.nb; i += 2)
    for (size_t j = 0; j < gc.statics.data[i + 1]; j++)
      mark(F(gc.statics.data[i])[j]);
  gc.snapshot = 0;
  if (!gc.sync && !major.started) {
    pthread_t id;
    pthread_attr_t attr;      /* the default size of its stack may be huge */
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, 1 << 20);
    if (pthread_create(&id, &attr, major_thread, 0)) gc.sync = 1;
    else major.started = 1;
  }
  pthread_mutex_lock(&major.mutex);
  SET(&major.phase, MARKING);
  pthread_cond_signal(&major.wake);
  pthread_mutex_unlock(&major.mutex);
  if (gc.sync) {
    major_cycle();
    SET(&major.phase, IDLE);
  }
}

/* Keep only the tasks which are not started. */
static void clean_tasks(thread *t) {
  int64_t n = 0;
  val old[TASKS];
  memcpy(old, t->tasks, sizeof(old));
  for (int64_t i = t->first; i < t->last; i++) {
    val v = old[i & (TASKS - 1)];
    if (STATE(resolve(v)) == UNIT) t->tasks[n++] = v;
  }
  memset(t->tasks + n, 0, (TASKS - n) * sizeof(val));
  t->first = 0;
  t->last = n;
}

/* The next size of the heap: larger if the collections cost too much. When all the blocks
   survive, this gains nothing, but it costs nothing and the next phase of the program may be
   different. [rate] is the number of visited words divided by the number of allocated words. */
static size_t next_size(thread *t, double rate) {
  size_t max = gc.nb == 2 && !t->keep ? 2 * gc.max : gc.max; /* there is no static heap */
  size_t s = rate < gc.threshold ? t->size - t->size / 4 : 2 * t->size;
  if (s < gc.min) s = gc.min;
  if (s > max) s = max;
  return s;
}

/* A block that survives once is kept in the static heap, because it may be dead at the next
   collection. But it is then visited twice: if many blocks survive, the next collection
   promotes them at once, except if the blocks kept by the last one are often dead.
   [promoted] and [kept] are the numbers of words promoted and kept by this collection,
   after the allocation of [size] words. */
static void choose_mode(thread *t, size_t promoted, size_t kept, size_t size) {
  int useless = !t->keep || t->kept < size / 8 || promoted * 2 > t->kept;
  t->direct = useless && (t->keep ? kept : promoted) * 4 > size;
  t->kept = t->keep ? kept : 0;
}

/* The address of a copy is visible before what it contains is copied too, maybe by other threads. Until
   then, it contains addresses of the minor heaps that are used now. So a thread that may have seen
   such a copy has an horizon, as if it had seen these heaps. A private collection does not see
   unfinished copies, and nobody sees its own ones. */
static word unfinished(void) {
  word h = oldest();
  return h < heaps.clock ? h : heaps.clock;
}

/* The next function is called with the mutex. */
static void see_copies(void) {
  if (!LOAD(&world.copying)) return;
  word h = unfinished();
  if (h < self.horizon) self.horizon = heaps.horizon[self.active] = h;
}

/* After reading a value of the major heap, given by another thread. */
static void see_value(void) {
  FENCE();
  if (self.alone || !LOAD(&world.copying)) return;
  lock();
  see_copies();
  unlock();
}

/* Before giving a value of the major heap to the other threads: they must call [see_value]. */
static void doubt(void) {
  if (self.horizon == NEVER || LOAD(&world.doubt)) return;
  FENCE();
  if (LOAD(&world.copying)) SET(&world.doubt, 1);
}

/* Before the copies of what the thread [t] uses. */
static void start_copies(thread *t) {
  if (self.alone) return;
  self.seen_copy = t->horizon != NEVER;
  __atomic_add_fetch(&world.copying, 1, __ATOMIC_SEQ_CST);
}

/* The result is true if this thread may have seen unfinished copies. */
static int end_copies(void) {
  if (self.alone) return 0;
  __atomic_sub_fetch(&world.copying, 1, __ATOMIC_SEQ_CST);
  return self.seen_copy && LOAD(&world.copying);
}

/* Will one of the [nb] results be changed ? */
static int results_moved(size_t nb) {
  for (size_t i = 0; i < nb; i++) if (self.results.data[2 * i] != self.results.data[2 * i + 1]) return 1;
  return 0;
}

/* Collect the minor heaps of [t]: this thread or a stopped one. The other threads
   can run, and do the same. During a major GC, [new_active] is done later. */
static void collect(thread *t, size_t need) {
  double start = now();
  trace(self.id, 'G');
  size_t from = t->hp - t->start, seen = self.seen, promoted = self.promoted;
  t->keep = gc.nb == 2 && !t->direct;
  int64_t nb_tasks = 0;
  val tasks[TASKS];
  lock();
  if (t->tasks) {
    clean_tasks(t);
    nb_tasks = t->last;
    memcpy(tasks, t->tasks, nb_tasks * sizeof(val));
  }
  t->private = !self.collecting;
  THREADS(u) if (u->horizon != NEVER) t->private = 0;
  self.alone = t->private || self.collecting;
  unlock();
  start_copies(t);
  for (fiber *f = t->fibers; f; f = f->link) visit_stack(t, f);
  t->restored = visit(t, t->restored, 0);
  for (int64_t i = 0; i < nb_tasks; i++) tasks[i] = visit(t, tasks[i], 0);
  if (world.nb == 1)
    for (size_t i = 0; i < gc.statics.nb; i += 2) {
      val *p = (val *)gc.statics.data[i];
      for (size_t j = 0; j < gc.statics.data[i + 1]; j++) p[j] = visit(t, p[j], 0);
    }
  for (size_t i = 0; i < t->fields.nb; i += 2) {
    val *u = (val *)t->fields.data[i];
    size_t j = t->fields.data[i + 1];
    /* the major GC may read this field: the copy must be written before */
    SET(u + j, visit(t, u[j], 0));
  }
  /* the other threads can see these results: they are changed at the end */
  size_t nb = t->grey.nb;
  self.results.nb = 0;
  for (size_t i = 0; i < nb; i++) {
    val r = LOAD(F(t->grey.data[i]) + 2);
    push(&self.results, (word)r);
    push(&self.results, (word)visit(t, r, 0));
  }
  visit_blocks(t, 0);
  int unsure = end_copies();
  if (unsure && (nb_tasks || results_moved(nb))) SET(&world.doubt, 1);
  self.alone = world.nb == 1;
  for (size_t i = 0; i < nb; i++) {
    val old = (val)self.results.data[2 * i], new = (val)self.results.data[2 * i + 1];
    if (old != new) CAS(F(t->grey.data[i]) + 2, &old, new);
  }
  /* what still points to a minor heap remains in the lists */
  size_t n = 0;
  for (size_t i = 0; i < t->grey.nb; i++) {
    val r = LOAD(F(t->grey.data[i]) + 2);
    if (!IS_ATOMIC(r) && r && in_minor(r) && heap_of(r) / SLOTS == t->id)
      t->grey.data[n++] = t->grey.data[i];
  }
  t->grey.nb = n;
  n = 0;
  for (size_t i = 0; i < t->fields.nb; i += 2) {
    word u = t->fields.data[i], j = t->fields.data[i + 1];
    val r = F(u)[j];
    if (IS_ATOMIC(r) || !r || !in_minor(r)) continue;
    t->fields.data[n++] = u;
    t->fields.data[n++] = j;
  }
  t->fields.nb = n;
  /* a field that is often written may be several times in the list */
  if (n > t->max_fields) {
    unique_pairs(&t->fields);
    t->max_fields = 2 * t->fields.nb + 1024;
  }
  /* a heap filled by half, because of another thread, says nothing about the size */
  if (gc.dynamic && from >= t->size / 2)
    t->size = next_size(t, (double)(self.seen - seen) * sizeof(val) / (from + 1));
  promoted = self.promoted - promoted;
  if (gc.nb == 2) choose_mode(t, promoted, self.seen - seen - promoted, from / sizeof(val));
  while (t->size < need) t->size *= 2;
  if (t->size > REGION) pml_abort("block too big");
  t->minors++;
  t->allocated += from / sizeof(val);
  __atomic_add_fetch(&major.used, self.promoted - self.counted, __ATOMIC_RELAXED);
  self.counted = self.promoted;
  lock();
  for (int64_t i = t->first; i < t->last; i++) t->tasks[i] = tasks[i];
  word h = unsure ? unfinished() : NEVER;
  if (t->static_ >= 0) retire(t->static_);
  t->static_ = t->keep ? t->active : -1;
  if (!t->keep) retire(t->active);
  else if (h < heaps.horizon[t->active]) heaps.horizon[t->active] = h;
  t->horizon = h;
  if (t->private)             /* the other threads could not take these tasks */
    for (int64_t i = t->first; i < t->last && world.hungry; i++) wake_one();
  t->private = 0;
  if (!self.collecting) {
    release();
    new_active(t);
  }
  unlock();
  double pause = now() - start;
  trace(self.id, 'g');
  t->minor_time += pause;
  if (pause > t->max_pause) t->max_pause = pause;
}

/* The values that [v] contains are copied in the major heap. */
static NOINLINE val promote(val v) {
  start_copies(&self);
  v = visit(&self, v, 1);
  visit_blocks(&self, 1);
  if (end_copies()) see_value();
  return v;
}

/* To call before the other threads can see a new value: no block of the major heap that it contains
   may point to the minor heaps of this thread. */
static inline void publish(void) {
  stack *s = &self.fields;
  if (LIKELY(!s->nb) || world.nb == 1) return;
  start_copies(&self);
  /* the block may only be reached when its new field is ready: it is changed after the copies */
  self.results.nb = 0;
  for (size_t i = 0; i < s->nb; i += 2)
    push(&self.results, (word)visit(&self, F(s->data[i])[s->data[i + 1]], 1));
  visit_blocks(&self, 1);
  if (end_copies()) see_value();
  for (size_t i = 0; i < s->nb; i += 2) SET(F(s->data[i]) + s->data[i + 1], (val)self.results.data[i / 2]);
  s->nb = 0;
}

/* A thread that waits is stopped. The next functions are called with the mutex. */
static void stop(void) {
  self.stopped = 1;
  world.stopped++;
  if (world.stopping) pthread_cond_signal(&world.all_stopped);
}

static void restart(void) {
  while (world.stopping || self.busy) pthread_cond_wait(&world.resume, &world.mutex);
  self.stopped = 0;
  world.stopped--;
}

/* Stop all the threads, and collect all the heaps. */
static void collect_all(size_t need, int is_major) {
  double start = now();
  world.stopping = 1;
  stop();
  THREADS(t) __atomic_store_n(&t->limit, 0, __ATOMIC_RELAXED);
  while (world.stopped < world.nb)
    pthread_cond_wait(&world.all_stopped, &world.mutex);
  self.collecting = 1;
  gc.stops++;
  if (is_major) start_snapshot();
  THREADS(t) collect(t, t == &self ? need : 0);
  THREADS(t) if (t->static_ >= 0) heaps.horizon[t->static_] = NEVER;
  release();
  world.doubt = 0;
  THREADS(t) new_active(t);
  if (is_major) end_snapshot();
  world.stopping = 0;
  self.collecting = 0;
  self.stopped = 0;
  world.stopped--;
  pthread_cond_broadcast(&world.resume);
  double pause = now() - start;
  if (pause > gc.max_pause) gc.max_pause = pause;
  gc.stop_time += pause;
}

/* Too many heaps are retired: ask the threads that may use them to do a GC, or do it
   if they wait. */
static void collect_others(void) {
  THREADS(t) {
    if (t == &self || t->horizon == NEVER || t->busy) continue;
    if (!t->stopped) __atomic_store_n(&t->limit, 0, __ATOMIC_RELAXED);
    else if (!world.stopping && free_slot(t) >= 0) {
      t->busy = 1;
      unlock();
      collect(t, 0);
      lock();
      t->busy = 0;
      pthread_cond_broadcast(&world.resume);
    }
  }
}

static int need_major(void) {
  if (LOAD(&major.phase) != IDLE) return 0;
  if (gc.stress || GC_TEST) return self.minors % 8 == 0;
  return LOAD(&major.used) > major.last + major.last / 2 + (4 << 20);
}

/* The program allocates faster than the major GC: wait for the end of the cycle. */
static void wait_major(void) {
  if (LOAD(&major.phase) == IDLE
      || LOAD(&major.used) < 2 * major.last + (16 << 20)) return;
  double start = now();
  pthread_mutex_lock(&world.mutex);
  stop();
  while (LOAD(&major.phase) != IDLE) pthread_cond_wait(&world.resume, &world.mutex);
  restart();
  gc.wait_time += now() - start;
  pthread_mutex_unlock(&world.mutex);
}

/* The heap is full, or another thread asks for a GC by changing [limit]: free at
   least [need] bytes. */
static NOINLINE void pml_gc(size_t need) {
  wait_major();
  if (world.nb == 1) {
    double start = now();
    int is_major = need_major();
    if (is_major) start_snapshot();
    collect(&self, need);
    if (is_major) end_snapshot();
    if (now() - start > gc.max_pause) gc.max_pause = now() - start;
    return;
  }
  lock();
  do {
    if (world.stopping) {
      stop();
      restart();
    } else if (free_slot(&self) < 0) collect_all(need, 0);
    else {
      unlock();
      collect(&self, need);
      lock();
      int n = 0;
      for (int i = 0; i < SLOTS; i++)
        n += heaps.state[self.id * SLOTS + i] == RETIRED;
      if (n > 2) collect_others();
      if (need_major() && !world.stopping) collect_all(need, 1);
    }
  } while (self.hp + need > self.start + self.size);
  unlock();
}
