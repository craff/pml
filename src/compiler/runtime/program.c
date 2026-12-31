/* Allocation of [n] words, for one or several blocks. */
#define FULL(n) \
  __builtin_expect(self.hp + (n) * sizeof(val)                                      \
                   > __atomic_load_n(&self.limit, __ATOMIC_RELAXED), 0)

static inline val alloc_cont(size_t size) {
  val *p = (val *)self.hp;
  self.hp += (size + 1) * sizeof(val);
  p[0] = (val)((word)size << 8 | CONT | 1);
  return p + 1;
}

/* The values used by a lazy block are not kept alive any more, only its state and its
   result. */
static inline void forget(val v) {
  word w = LOAD(&W(v));
  if (!(w & 1) || KIND(w) != LAZY || WSIZE(w) <= 3) return;
  int minor = in_minor(v);
  if (!minor) {
    for (size_t i = 3; i < LAST(w); i++) shade(F(v)[i]);
    size_t i = LAST(w);
    for (word m = MASK(w); m; m >>= 1, i++) if (m & 1) shade(F(v)[i]);
  }
  while ((w & 1) && WSIZE(w) > 3) {
    word new = (w & ~((word)0xffffff << 8)) | 2 << 8 | 1 << 18;
    if (world.nb == 1 && minor) { W(v) = new; return; }
    if (CAS(&W(v), &w, new)) return;
  }
}

/* The values used by the block have been read. */
static inline void start_lazy(val v) { forget(resolve(v)); }

static inline int is_done(val v) {
  if (STATE(v) != DONE) v = resolve(v);
  return STATE(v) == DONE;
}

/* Read a result which is in a minor heap of another thread. This heap is not used
   again before the lazy value is updated: if the result is still the same after
   [hold], the heap contains it. The horizon may have changed during a private
   collection of this heap, so it is not enough to look at it. */
static NOINLINE val foreign_result(val v) {
  for (;;) {
    val r = LOAD(F(v) + 2);
    if (IS_ATOMIC(r) || !r) return r;
    if (!foreign(r)) { see_value(); return r; }
    int i = heap_of(r);
    if (self.horizon == NEVER || self.horizon > LOAD(&heaps.horizon[i])
        || LOAD(&world.threads[i / SLOTS]->private)) {
      lock();
      int held = hold(i);
      unlock();
      if (!held) { sched_yield(); continue; }
    }
    FENCE();
    if (LOAD(F(v) + 2) == r) return r;
  }
}

/* Result of a lazy value which is done. If this block is a copy that this thread may
   see before the end of a collection, the same is true for the result. */
static inline val result(val v) {
#ifdef PARALLEL
  int copy = self.horizon != NEVER || LOAD(&world.doubt);
  if (STATE(v) != DONE) { v = resolve(v); copy = 1; }
  val r = LOAD(F(v) + 2);
  if (IS_ATOMIC(r) || !r) return r;
  if (foreign(r)) return foreign_result(v);
  if (copy && !in_minor(r)) see_value();
  return r;
#else
  return F(STATE(v) == DONE ? v : resolve(v))[2];
#endif
}

/* The result is in the major heap, or in a minor heap of the thread that writes it in
   its own block or in a block of the major heap. */
static void set_lazy(val v, val r) {
  publish();
  for (;;) {
    val u = resolve(v), x = r;
    int minor = in_minor(u), young = !IS_ATOMIC(r) && r && in_minor(r);
    if (world.nb > 1 && !IS_ATOMIC(r) && r) {
      if (young ? foreign(r) || foreign(u) : 0) {
        x = promote(r);
        young = 0;
      }
      if (!young) doubt();
    }
    if (!minor) shade(LOAD(F(u) + 2));
    SET(F(u) + 2, x);
    if (!minor && KIND(W(u)) == STATIC) push(&self.lazys, (word)u);
    if (!minor && young) push(&self.grey, (word)u);
    if (world.nb == 1) { F(u)[1] = DONE; forget(u); return; }
    PAUSE();
    val s = __atomic_exchange_n(F(u) + 1, DONE, __ATOMIC_SEQ_CST);
    if (IS_WAITED(s)) notify(s);
    forget(u);                /* again: it may have been copied during [start_lazy] */
    FENCE();
    if (resolve(v) == u) return;
  }
}

static inline int is_young(val v) { return !IS_ATOMIC(v) && v && in_minor(v); }

/* The program does not use the field [i] of [u] any more, and only this thread can reach
   [u]. The blocks of the major heap do not point to minor heaps, except when they are in
   [fields]: the other threads can not see them before [publish]. */
static void write_field(val u, int64_t i, val r) {
  if (is_young(r) && (!in_minor(u) || foreign(r))) {
    if (foreign(r)) r = promote(r);
    else if (!is_young(LOAD(F(u) + i))) {  /* otherwise it is already in the list */
      push(&self.fields, (word)u);
      push(&self.fields, i);
    }
  }
  if (in_minor(u)) F(u)[i] = r;
  else {                      /* the major GC may read it at the same time */
    shade(LOAD(F(u) + i));
    SET(F(u) + i, r);
  }
}

/* The global variables are only written once, and any thread can read them. */
static val global(val v) {
  if (world.nb == 1 || IS_ATOMIC(v) || !v) return v;
  publish();
  v = promote(v);
  while (self.horizon != NEVER && LOAD(&world.copying)) sched_yield();
  return v;
}

/* The functions that the program calls. The ones that may do a GC have the allocation
   pointer as first argument, and as first result. */
typedef struct { char *hp; val v; } result_hp;

#define ENTER(hp_)                                                                  \
  (self.hp = (hp_),                                                                 \
   self.run->last_frame = (frame){ (word)__builtin_return_address(0), CALLER_SP(),  \
                                   *(char **)__builtin_frame_address(0) })

API NOINLINE __attribute__((cold)) char *pml_collect(char *hp, size_t need) {
  ENTER(hp);
  pml_gc(need);
  return self.hp;
}

/* Call a function of C that may wait: this thread is stopped, so the others do not wait for it. */
typedef struct { char *hp; uint64_t n; } result_c;
typedef API uint64_t (*function_c)(uint64_t, uint64_t, uint64_t, uint64_t);
API NOINLINE result_c pml_call_c(char *hp, function_c f, uint64_t a, uint64_t b, uint64_t c, uint64_t d) {
  ENTER(hp);
  if (world.nb == 1) return (result_c){ hp, f(a, b, c, d) };
  lock();
  stop();
  unlock();
  uint64_t n = f(a, b, c, d);
  lock();
  restart();
  unlock();
  return (result_c){ self.hp, n };
}

API int pml_full(char *hp, size_t n) {
  return __builtin_expect(hp + n > __atomic_load_n(&self.limit, __ATOMIC_RELAXED), 0);
}

API char *pml_enter(char *base) {
  char *old = self.run->base;
  self.run->base = base;
  return old;
}
API void pml_leave(char *old) { self.run->base = old; }
API void pml_set_root(val v) { self.run->root = v; }
API val pml_get_root(void) {
  val v = self.run->root;
  self.run->root = UNIT;
  return v;
}

/* The frame of this function is below the one of [pml_capture], which is copied
   entirely. */
static NOINLINE cont *new_cont(char *base) {
  char *top = __builtin_frame_address(0);
  size_t n = (base - top + sizeof(val) - 1) & ~(sizeof(val) - 1);
  size_t size = (sizeof(cont) + n) / sizeof(val) + 1;
  if (FULL(size + 1)) pml_gc((size + 1) * sizeof(val));
  cont *k = alloc_cont(size);
  k->top = top;
  k->base = base;
  k->delim = self.run->base;
  k->last_frame = self.run->last_frame;
  return k;
}

API NOINLINE result_hp pml_capture(char *hp) {
  __builtin_unwind_init();
  ENTER(hp);
  cont *k = new_cont(self.run->base);
  if (SETJMP(k->regs)) return (result_hp){ self.hp, UNIT };
  memcpy(k->data, k->top, k->base - k->top);
  char *slot = (char *)stub_slot(self.run);
  if (slot && slot < k->base)
    *(word *)(k->data + (slot - k->top)) = self.run->real;
  return (result_hp){ self.hp, k };
}

/* The frames below this one are still there when the continuation is used: only this frame
   is copied. */
API NOINLINE result_hp pml_mark(char *hp) {
  __builtin_unwind_init();
  ENTER(hp);
  cont *k = new_cont(self.run->last_frame.sp);
  if (SETJMP(k->regs)) return (result_hp){ self.hp, UNIT };
  memcpy(k->data, k->top, k->base - k->top);
  return (result_hp){ self.hp, k };
}

/* Arguments that are not in registers. */
#define MAX_ARGS 1024
static LOCAL val more_args[MAX_ARGS];
API val *pml_arg(size_t i) { return more_args + i; }

API val pml_restored(void) { return self.restored; }

API int pml_is_done(val v) { return is_done(v); }
API val pml_result(val v) { return result(v); }
API void pml_start_lazy(val v) { start_lazy(v); }
API void pml_set_lazy(val v, val r) {
#ifdef PARALLEL
  if (events) end_task((word)F(v)[0]);
#endif
  set_lazy(v, r);
}
API val pml_global(val v) { return global(v); }
/* Is it in a minor heap of this thread, without a copy in the major heap? */
API _Bool pml_young(val v) { return in_minor(v) && !foreign(v) && (LOAD(&W(v)) & 1); }
/* The last copy of a block that will be written. The GC of another thread may copy a block of
   its own heap at the same time: we must write in the major heap. */
API val pml_last(val v) {
  if (IS_ATOMIC(v) || !v) return v;
  word w = LOAD(&W(v));
  /* a branch: the processor reads the fields without waiting for the header */
  if (__builtin_expect(!(w & 1), 0)) {
    v = NEW(w);
    if (w & BY_OTHER) see_value();
  }
  return foreign(v) ? promote(v) : v;
}
/* Can any block of a minor heap of this thread point to this value? */
API _Bool pml_own(val v) { return IS_ATOMIC(v) || !foreign(v); }
/* Fill a block that only this thread knows. This is rare, so it saves the registers itself. */
NOINLINE __attribute__((cold, preserve_most)) void pml_plug(val u, int64_t i, val r) { write_field(pml_last(u), i, r); }
static NOINLINE __attribute__((preserve_most)) void change_field(val u, int64_t i, val r) { write_field(u, i, r); }
API void pml_write(val u, int64_t i, val r) { if (LOAD(F(u) + i) != r) change_field(u, i, r); }
API void pml_print(const char *s) { fputs(s, stdout); }

static NOINLINE _Noreturn void restore_stack(cont *k) {
  self.run->base = k->delim;
  if (self.run->seen_sp <= k->base) forget_frames(self.run);
  memcpy(k->top, k->data, k->base - k->top);
  LONGJMP(k->regs);
}

static NOINLINE _Noreturn void restore(val c, val v) {
  cont *k = c;
  char *here = __builtin_frame_address(0);
  self.restored = v;
  if (here > k->top - 256) { /* do not overwrite our own frame */
    volatile char *p = alloca(here - k->top + 512);
    p[0] = 0;
  }
  restore_stack(k);
}

static void add_static(void *p, size_t size) {
  push(&gc.statics, (word)p);
  push(&gc.statics, size / sizeof(val));
}
