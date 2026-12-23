/* Runtime of the programs compiled by PML. */
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <alloca.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <time.h>
#include <pthread.h>

/* Values are pointers to blocks, or odd integers for constructors without
   argument. Dead values and the empty record are UNIT. See GC.md. */
typedef void *val;
typedef uintptr_t word;
#define F(v) ((val *)(v))
#define UNIT ((val)0)
#define ATOM(n) ((val)(intptr_t)(2 * (n) + 1))
#define IS_ATOMIC(v) ((intptr_t)(v) & 1)
#define ATOM_INDEX(v) ((intptr_t)(v) >> 1)

/* If necessary, the first word of a block is a header with the index of the
   constructor and the size of the record. */
#define HEADER(index, size) ((val)(intptr_t)((index) << 16 | (size)))
#define BLOCK_INDEX(v) ((intptr_t)F(v)[0] >> 16)
#define SIZE(v) ((intptr_t)F(v)[0] & 0xffff)
#define FIELD(v, i) F(v)[1 + (i) % SIZE(v)]
#define INDEX(v) (IS_ATOMIC(v) ? ATOM_INDEX(v) : BLOCK_INDEX(v))
#define ARG(v) (IS_ATOMIC(v) ? UNIT : F(v)[1])

/* The word before a block: odd, or the new address of the block. */
#define MARK 2                /* visited by the minor GC, in the active heap */
#define MAJOR_MARK 4          /* visited by the major GC */
#define KIND(w) ((w) & 24)
#define VALUES 0              /* all the fields are values */
#define SKIP 8                /* the first field is not a value */
#define CONT 16               /* continuation */
#define STATIC 24             /* constant closure */
#define WORD(size, kind) ((val)((word)(size) << 5 | (kind) | 1))
#define WSIZE(w) ((w) >> 5)
#define W(v) (((word *)(v))[-1])

/* The last word of a frame of the shadow stack: its size, and is it clean ? */
#define FRAME(n) ((val)(word)((n) << 2))
#define CLEAN 1
#define STATIC_CLEAN 2

#ifdef PARALLEL
#define LOCAL __thread
#else
#define LOCAL
#endif
#define NOINLINE __attribute__((noinline))
#define UNUSED __attribute__((unused))
#define LIKELY(b) __builtin_expect(!!(b), 1)

static NOINLINE UNUSED _Noreturn void pml_abort(const char *msg) {
  fflush(stdout);
  fprintf(stderr, "pml: %s\n", msg);
  exit(2);
}

/* A stack of words. */
typedef struct { word *data; size_t nb, max; } stack;
static inline void push(stack *s, word w) {
  if (s->nb == s->max) {
    s->max = s->max ? 2 * s->max : 1024;
    s->data = realloc(s->data, s->max * sizeof(word));
    if (!s->data) pml_abort("out of memory");
  }
  s->data[s->nb++] = w;
}

/* State of a thread. */
typedef struct {
  char *hp, *limit;           /* allocation in the active heap */
  char *start;                /* of the active heap */
  val *stack, *top;           /* shadow stack, [top] is only known when it stops */
  char *base;                 /* bottom of the C stack for [save] */
  val *shadow_base;           /* the same for the shadow stack */
  val restored;
  stack grey;                 /* what is new since the last GC, see [gc] below */
  stack static_grey;
  stack conts;
  stack lazys;
  val *tasks;                 /* circular list of tasks */
  long first, last;           /* only the thread itself changes [last] */
  val stolen;                 /* task that this thread tries to take */
} thread;

static LOCAL thread self;

/* State of the GC, only used by one thread when all the others are stopped. */
static struct {
  char *heap[3];              /* minor heaps, for all the threads */
  size_t size[3];             /* sizes for each thread, in bytes */
  int active, nb;             /* active heap, number of minor heaps */
  size_t min, max;            /* limits for the size of a minor heap */
  int dynamic, stress;
  char *sp;                   /* heaps=3: allocation in the static heap */
  int current, full;          /* heaps=3: static heap, is it collected? */
  /* choice of the size */
  size_t since_seen;          /* [seen] before the last collection */
  struct { size_t size; double rate; } last[3]; /* the last collections */
  double threshold;           /* no growth below this rate */
  size_t reserved;            /* memory reserved for each minor heap of a thread */
  size_t span;                /* and for all the threads */
  stack todo;                 /* blocks to visit */
  stack grey;                 /* fields of the major heap to visit: block, index */
  stack static_grey;          /* the same for the static heap, if it is not scanned */
  stack conts;                /* continuations to visit */
  stack statics;              /* arrays of values: address, size */
  stack lazys;                /* constant lazy values that have been computed */
  stack frames;
  long minors, majors, fulls;
  size_t promoted, copied, allocated, max_minor, seen;
  double minor_time, major_time, max_pause;
} gc;

#define TASKS 1024            /* a power of 2 */
#define MAX_THREADS 256

static struct {
  thread *threads[MAX_THREADS];
  int nb;                     /* number of threads */
  int max_active;             /* number of threads that can run together */
  /* protected by [mutex] */
  int active;                 /* number of threads that run */
  int idle;                   /* number of threads without any task */
  int stopped;                /* number of threads that wait */
  int stopping;               /* a GC is running, or waits for the threads */
  int hungry;                 /* a new task can be started now */
  long started;               /* number of tasks started by the workers */
  pthread_mutex_t mutex;
  pthread_cond_t all_stopped, resume, work, done;
} world = { .nb = 1, .max_active = 1, .active = 1,
            .mutex = PTHREAD_MUTEX_INITIALIZER,
            .all_stopped = PTHREAD_COND_INITIALIZER,
            .resume = PTHREAD_COND_INITIALIZER,
            .work = PTHREAD_COND_INITIALIZER,
            .done = PTHREAD_COND_INITIALIZER };

#define THREADS(t) \
  for (int t##_ = 0; t##_ < world.nb; t##_++) \
    for (thread *t = world.threads[t##_]; t; t = 0)

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}

/* {5 Major heap} */

#define PAGE (1 << 16)
#define CLASSES 34            /* sizes in words, with the word before the block */
typedef struct page { struct page *next; word pad; word cells[]; } page;
typedef struct big { struct big *next; size_t size; word cells[]; } big;
static struct {
  word *free[CLASSES];
  page *pages[CLASSES];
  big *bigs;
  size_t used, last;          /* in words, now and after the last major GC */
  stack todo;
} major;

static word *major_page(size_t n) {
  page *p = aligned_alloc(PAGE, PAGE);
  if (!p) pml_abort("out of memory");
  p->next = major.pages[n];
  major.pages[n] = p;
  word *list = 0;
  for (long i = (PAGE - sizeof(page)) / sizeof(word) / n - 1; i >= 0; i--) {
    word *c = p->cells + i * n;
    c[0] = 0;
    c[1] = (word)list;
    list = c;
  }
  return list;
}

static val major_alloc(size_t size) {
  size_t n = size + 1;
  major.used += n;
  word *c;
  if (n < CLASSES) {
    c = major.free[n];
    if (!c) c = major_page(n);
    major.free[n] = (word *)c[1];
  } else {
    big *b = malloc(sizeof(big) + n * sizeof(word));
    if (!b) pml_abort("out of memory");
    b->next = major.bigs;
    b->size = n;
    major.bigs = b;
    c = b->cells;
  }
  return c + 1;
}

/* {5 Continuations} */

/* The C stack and the shadow stack are copied between [save] and the enclosing
   [delim], and copied back at the same address by [restore]. */
typedef struct {
  jmp_buf regs;
  char *top, *base;
  val *shadow_top, *shadow_base;
  size_t size, shadow_size;
  char data[];
} cont;

/* {5 Visit of the blocks} */

static inline int in_heap(val v, int i) {
  return (word)v - (word)gc.heap[i] < gc.span;
}
static inline int in_minor(val v) {
  return (word)v - (word)gc.heap[0] < gc.nb * gc.span;
}

/* Call [f] on each value of a block. */
#define VISIT(b, w, f)                                                         \
  do {                                                                         \
    val *b_ = F(b);                                                            \
    size_t n_ = WSIZE(w);                                                      \
    for (size_t i_ = KIND(w) != VALUES; i_ < n_; i_++) f(b_ + i_);             \
  } while (0)

static inline void minor_visit(val *p) {
  val v = *p;
  if (IS_ATOMIC(v) || !v || !in_minor(v)) return;
  word w = W(v);
  if (gc.nb == 3 && !in_heap(v, 0) && !(gc.full && in_heap(v, 3 - gc.current)))
    return;
  if (!(w & 1)) { *p = (val)w; return; }
  if (gc.nb == 3 && in_heap(v, 0)) {
    size_t n = WSIZE(w);
    val c = (val *)gc.sp + 1;
    gc.sp += (n + 1) * sizeof(val);
    W(c) = w;
    memcpy(c, v, n * sizeof(val));
    W(v) = (word)c;
    gc.copied += n + 1;
    *p = c;
    push(&gc.todo, (word)c);
    return;
  }
  if (gc.nb == 2 && in_heap(v, gc.active)) {
    if (w & MARK) return;
    W(v) = w | MARK;
    push(&gc.todo, (word)v);
    return;
  }
  size_t n = WSIZE(w);
  val c = major_alloc(n);
  W(c) = w & ~(word)(MARK | MAJOR_MARK);
  memcpy(c, v, n * sizeof(val));
  W(v) = (word)c;
  gc.promoted += n + 1;
  *p = c;
  push(&gc.todo, (word)c);
}

/* Visit the frames between two addresses, from the top to the first clean one. */
static void minor_frames(val *bottom, val *top) {
  int clean = 1;
  gc.frames.nb = 0;
  while (top > bottom) {
    word n = (word)top[-1];
    if (n & CLEAN) break;
    if ((n & STATIC_CLEAN) && gc.nb == 3 && !gc.full) { clean = 0; break; }
    push(&gc.frames, (word)(top - 1));
    n >>= 2;
    top -= n + 1;
    for (word i = 0; i < n; i++) minor_visit(top + i);
  }
  while ((clean || gc.nb == 3) && gc.frames.nb) {
    val *p = (val *)gc.frames.data[--gc.frames.nb];
    word n = (word)*p >> 2;
    *p = (val)((word)*p | STATIC_CLEAN);
    for (word i = 1; clean && i <= n; i++)
      if (!IS_ATOMIC(p[-i]) && p[-i] && in_minor(p[-i])) clean = 0;
    if (clean) *p = (val)((word)*p | CLEAN);
  }
}

static inline val *cont_shadow(cont *k) { return (val *)(k->data + k->size); }

static void major_visit(val *p) {
  val v = *p;
  if (IS_ATOMIC(v) || !v) return;
  word w = W(v);
  if ((w & MAJOR_MARK) || KIND(w) == STATIC) return;
  W(v) = w | MAJOR_MARK;
  push(&major.todo, (word)v);
}

static void major_frames(val *bottom, val *top) {
  while (top > bottom) {
    word n = (word)top[-1] >> 2;
    top -= n + 1;
    for (word i = 0; i < n; i++) major_visit(top + i);
  }
}

static void sweep(void) {
  for (int n = 2; n < CLASSES; n++) {
    word *list = 0;
    for (page *p = major.pages[n]; p; p = p->next)
      for (long i = (PAGE - sizeof(page)) / sizeof(word) / n - 1; i >= 0; i--) {
        word *c = p->cells + i * n;
        if (c[0] & MAJOR_MARK) {
          c[0] &= ~(word)MAJOR_MARK;
          major.used += n;
        } else {
          c[0] = 0;
          c[1] = (word)list;
          list = c;
        }
      }
    major.free[n] = list;
  }
  for (big **p = &major.bigs; *p;) {
    big *b = *p;
    if (b->cells[0] & MAJOR_MARK) {
      b->cells[0] &= ~(word)MAJOR_MARK;
      major.used += b->size;
      p = &b->next;
    } else {
      *p = b->next;
      free(b);
    }
  }
}

/* Called just after a minor GC. */
static void major_gc(void) {
  double t = now();
  gc.majors++;
  THREADS(t) {
    major_frames(t->stack, t->top);
    major_visit(&t->restored);
    for (long i = t->first; i < t->last; i++) major_visit(t->tasks + i);
  }
  for (size_t i = 0; i < gc.statics.nb; i += 2)
    for (size_t j = 0; j < gc.statics.data[i + 1]; j++)
      major_visit(F(gc.statics.data[i]) + j);
  for (size_t i = 0; i < gc.lazys.nb; i++) major_visit(F(gc.lazys.data[i]) + 2);
  while (major.todo.nb) {
    val v = (val)major.todo.data[--major.todo.nb];
    word w = W(v);
    if (KIND(w) == CONT) {
      cont *k = v;
      major_frames(cont_shadow(k), cont_shadow(k) + k->shadow_size);
    } else
      VISIT(v, w, major_visit);
  }
  /* forget the dead blocks */
  size_t n = 0;
  for (size_t i = 0; i < gc.grey.nb; i += 2)
    if (W(gc.grey.data[i]) & MAJOR_MARK) {
      gc.grey.data[n++] = gc.grey.data[i];
      gc.grey.data[n++] = gc.grey.data[i + 1];
    }
  gc.grey.nb = n;
  n = 0;
  for (size_t i = 0; i < gc.conts.nb; i++)
    if (W(gc.conts.data[i]) & MAJOR_MARK) gc.conts.data[n++] = gc.conts.data[i];
  gc.conts.nb = n;
  major.used = 0;
  sweep();
  major.last = major.used;
  gc.major_time += now() - t;
}

static void set_heap(int i) {
  gc.active = i;
  for (int k = 0; k < world.nb; k++) {
    thread *t = world.threads[k];
    t->start = t->hp = gc.heap[i] + k * gc.reserved;
    __atomic_store_n(&t->limit, gc.stress ? t->hp : t->hp + gc.size[i],
                     __ATOMIC_RELAXED);
  }
}

static void move_list(stack *a, stack *b) {
  for (size_t i = 0; i < b->nb; i++) push(a, b->data[i]);
  b->nb = 0;
}

/* Values of the state of a lazy block (second field). */
#define DONE ATOM(1)
#define RUNNING ATOM(2)
#define WAITED ATOM(3)        /* running, and a thread waits for the result */
#define STATE(v) __atomic_load_n(F(v) + 1, __ATOMIC_ACQUIRE)
#define IS_DONE(v) (STATE(v) == DONE)

/* Keep only the tasks which are not started. */
static void clean_tasks(thread *t) {
  if (!t->tasks) return;
  long n = 0;
  val old[TASKS];
  memcpy(old, t->tasks, sizeof(old));
  for (long i = t->first; i < t->last; i++) {
    val v = old[i & (TASKS - 1)];
    if (STATE(v) == UNIT) t->tasks[n++] = v;
  }
  memset(t->tasks + n, 0, (TASKS - n) * sizeof(val));
  t->first = 0;
  t->last = n;
}

/* Search of the best size by trichotomy, from the last three collections. [size] is
   the size of the heap that has just been filled, and [rate] the number of visited
   words divided by the number of allocated words. */
static size_t trichotomy(size_t size, double rate) {
  gc.last[2] = gc.last[1];
  gc.last[1] = gc.last[0];
  gc.last[0].size = size;
  gc.last[0].rate = rate;
  size_t s;
  if (rate < gc.threshold) s = size - size / 4;
  else {
    int lo = 0, hi = 0, best = 0;
    for (int i = 1; i < 3; i++) {
      if (!gc.last[i].size) continue;
      if (gc.last[i].size < gc.last[lo].size) lo = i;
      if (gc.last[i].size > gc.last[hi].size) hi = i;
      double a = gc.last[i].rate, b = gc.last[best].rate;
      int larger = gc.last[i].size > gc.last[best].size;
      if (a < b * 0.9 || (a < b * 1.1 && !larger)) best = i;
    }
    size_t l = gc.last[lo].size, h = gc.last[hi].size, b = gc.last[best].size;
    if (b == h) s = 2 * h;
    else if (b == l) s = l / 2;
    else s = h - b > b - l ? (h + b) / 2 : (b + l) / 2;
  }
  if (s < gc.min) s = gc.min;
  if (s > gc.max) s = gc.max;
  return s;
}

/* Collect the minor heaps of all the threads, which are stopped. */
static void collect(size_t need) {
  double start = now();
  size_t from = 0;
  THREADS(t) {
    from += t->hp - t->start;
    move_list(&gc.grey, &t->grey);
    move_list(&gc.static_grey, &t->static_grey);
    move_list(&gc.conts, &t->conts);
    move_list(&gc.lazys, &t->lazys);
    clean_tasks(t);
  }
  int old = gc.nb == 2 ? !gc.active : gc.active;
  gc.minors++;
  if (gc.nb == 3) {
    old = 0;
    gc.full = gc.stress ? gc.minors % 3 == 0
      : gc.sp > gc.heap[gc.current] + gc.size[gc.current];
    if (gc.full) {
      gc.current = 3 - gc.current;
      gc.sp = gc.heap[gc.current];
      gc.static_grey.nb = 0;
      gc.fulls++;
    }
  }
  gc.allocated += from / sizeof(val);
  THREADS(t) {
    minor_frames(t->stack, t->top);
    minor_visit(&t->restored);
    for (long i = t->first; i < t->last; i++) minor_visit(t->tasks + i);
  }
  for (size_t i = 0; i < gc.statics.nb; i += 2)
    for (size_t j = 0; j < gc.statics.data[i + 1]; j++)
      minor_visit(F(gc.statics.data[i]) + j);
  for (size_t i = 0; i < gc.lazys.nb; i++) minor_visit(F(gc.lazys.data[i]) + 2);
  size_t nb = gc.grey.nb;
  for (size_t i = 0; i < nb; i += 2)
    minor_visit(F(gc.grey.data[i]) + gc.grey.data[i + 1]);
  for (size_t i = 0; i < gc.static_grey.nb; i++)
    minor_visit(F(gc.static_grey.data[i]) + 2);
  gc.static_grey.nb = 0;
  size_t nc = gc.conts.nb;
  for (size_t i = 0; i < nc; i++) {
    cont *k = (cont *)gc.conts.data[i];
    minor_frames(cont_shadow(k), cont_shadow(k) + k->shadow_size);
  }
  while (gc.todo.nb) {
    val v = (val)gc.todo.data[--gc.todo.nb];
    word w = W(v);
    gc.seen += WSIZE(w) + 1;
    VISIT(v, w, minor_visit);
    if (gc.nb >= 2 && KIND(w) == SKIP && !in_minor(v))
      /* a lazy value of the static heap may point to the active heap */
      for (size_t i = 1; i < WSIZE(w); i++)
        if (!IS_ATOMIC(F(v)[i]) && F(v)[i] && in_minor(F(v)[i])) {
          push(&gc.grey, (word)v);
          push(&gc.grey, i);
        }
  }
  /* what still points to a minor heap remains in the lists */
  size_t n = 0;
  for (size_t i = 0; i < gc.grey.nb; i += 2) {
    val v = F(gc.grey.data[i])[gc.grey.data[i + 1]];
    if (IS_ATOMIC(v) || !v || !in_minor(v)) continue;
    gc.grey.data[n++] = gc.grey.data[i];
    gc.grey.data[n++] = gc.grey.data[i + 1];
  }
  gc.grey.nb = n;
  n = 0;
  for (size_t i = 0; i < gc.conts.nb; i++) {
    cont *k = (cont *)gc.conts.data[i];
    if (k->shadow_size
        && !((word)cont_shadow(k)[k->shadow_size - 1] & CLEAN))
      gc.conts.data[n++] = (word)k;
  }
  gc.conts.nb = n;
  if (gc.stress)
    for (int k = 0; k < world.nb; k++)
      memset(gc.heap[old] + k * gc.reserved, 0xaa, need > 4096 ? need : 4096);
  if (gc.stress && gc.nb == 3 && gc.full) memset(gc.heap[3 - gc.current], 0xaa, 4096);
  if (gc.dynamic) {
    size_t v = (gc.seen - gc.since_seen) * sizeof(val);
    gc.since_seen = gc.seen;
    size_t n = trichotomy(gc.size[gc.active], (double)v / (from + 1));
    if (gc.nb == 3) gc.size[1] = gc.size[2] = n;
    gc.size[old] = n;
    if (n > gc.max_minor) gc.max_minor = n;
  }
  while (gc.size[old] < need) gc.size[old] *= 2;
  if (gc.size[old] > gc.reserved) pml_abort("block too big");
  if (gc.size[old] > gc.max_minor) gc.max_minor = gc.size[old];
  set_heap(old);
  gc.minor_time += now() - start;
  if (major.used > major.last + major.last / 2 + (4 << 20) || gc.stress)
    {
      major_gc();
      if (gc.nb == 3)
        for (val *p = (val *)gc.heap[gc.current]; (char *)p < gc.sp;
             p += WSIZE((word)*p) + 1)
          *p = (val)((word)*p & ~(word)MAJOR_MARK);
    }
  double pause = now() - start;
  if (pause > gc.max_pause) gc.max_pause = pause;
}

/* A thread that waits is stopped: the GC can start. The next two functions are
   called with the mutex. */
static void stop(val *top) {
  self.top = top;
  world.stopped++;
  if (world.stopping) pthread_cond_signal(&world.all_stopped);
}

static void restart(void) {
  while (world.stopping) pthread_cond_wait(&world.resume, &world.mutex);
  world.stopped--;
}

/* The heap is full, or another thread asks for a GC by changing [limit]: free at
   least [need] bytes. */
static NOINLINE void pml_gc(val *top, size_t need) {
  if (world.nb == 1) {
    self.top = top;
    collect(need);
    return;
  }
  pthread_mutex_lock(&world.mutex);
  do {
    if (world.stopping) {
      stop(top);
      restart();
    } else {
      world.stopping = 1;
      stop(top);
      THREADS(t) __atomic_store_n(&t->limit, 0, __ATOMIC_RELAXED);
      while (world.stopped < world.nb)
        pthread_cond_wait(&world.all_stopped, &world.mutex);
      collect(need);
      world.stopping = 0;
      world.stopped--;
      pthread_cond_broadcast(&world.resume);
    }
  } while (self.hp + need > self.start + gc.size[gc.active]);
  pthread_mutex_unlock(&world.mutex);
}

/* Allocation of [n] words, for one or several blocks. */
#define FULL(n) \
  __builtin_expect(self.hp + (n) * sizeof(val)                                 \
                   > __atomic_load_n(&self.limit, __ATOMIC_RELAXED), 0)

static inline UNUSED val alloc(size_t size, int kind) {
  val *p = (val *)self.hp;
  self.hp += (size + 1) * sizeof(val);
  p[0] = WORD(size, kind);
  return p + 1;
}

/* The values used by a lazy block are not kept alive any more. Only the size in [W]
   changes. With heaps=3, the static heap must keep the size of its blocks. */
static inline void forget(val v) {
  word w = W(v);
  if (KIND(w) != STATIC && (gc.nb < 3 || !in_minor(v) || in_heap(v, 0)))
    W(v) = (w & 31) | 3 << 5;
}

/* The values used by the block have been read. If it is not a task, another thread may
   also compute it. */
static UNUSED inline void start_lazy(val v) {
  if (world.nb == 1 || STATE(v) != UNIT) forget(v);
}

/* Result of a lazy value. The test is for [v] and not for its content, because the
   result may be in any heap. */
static UNUSED void set_lazy(val v, val r) {
  F(v)[2] = r;
  forget(v);
  if (KIND(W(v)) == STATIC) push(&self.lazys, (word)v);
  else if (!in_minor(v) && !IS_ATOMIC(r) && r && in_minor(r)) {
    push(&self.grey, (word)v);
    push(&self.grey, 2);
  } else if (gc.nb == 3 && in_minor(v) && !in_heap(v, 0) && !IS_ATOMIC(r) && r
             && in_heap(r, 0))
    push(&self.static_grey, (word)v);
  if (STATE(v) == UNIT) __atomic_store_n(F(v) + 1, DONE, __ATOMIC_RELEASE);
  else if (__atomic_exchange_n(F(v) + 1, DONE, __ATOMIC_ACQ_REL) == WAITED) {
    pthread_mutex_lock(&world.mutex);
    pthread_cond_broadcast(&world.done);
    pthread_mutex_unlock(&world.mutex);
  }
}

typedef val (*fun)(val, val, val *);

static NOINLINE UNUSED val delim(fun f, val env, val *top) {
  char *old = self.base;
  val *shadow = self.shadow_base;
  self.base = __builtin_frame_address(0);
  self.shadow_base = top;
  val r = f(UNIT, env, top);
  self.base = old;
  self.shadow_base = shadow;
  return r;
}

static NOINLINE UNUSED cont *new_cont(val *shadow_top) {
  char *top = __builtin_frame_address(0);
  size_t n = (self.base - top + sizeof(val) - 1) & ~(sizeof(val) - 1);
  size_t m = shadow_top - self.shadow_base;
  size_t size = (sizeof(cont) + n) / sizeof(val) + 1 + m;
  if (world.nb > 1) pthread_mutex_lock(&world.mutex);
  cont *k = major_alloc(size);
  if (world.nb > 1) pthread_mutex_unlock(&world.mutex);
  W(k) = (word)WORD(size, CONT);
  k->top = top;
  k->base = self.base;
  k->size = n;
  k->shadow_top = shadow_top;
  k->shadow_base = self.shadow_base;
  k->shadow_size = m;
  memcpy(cont_shadow(k), self.shadow_base, m * sizeof(val));
  push(&self.conts, (word)k);
  return k;
}

static NOINLINE UNUSED val save(fun f, val env, val *top) {
  __builtin_unwind_init();
  cont *k = new_cont(top);
  if (setjmp(k->regs)) return self.restored;
  memcpy(k->data, k->top, k->base - k->top);
  return f(k, env, top);
}

static NOINLINE UNUSED _Noreturn void restore_stack(cont *k) {
  self.base = k->base;
  self.shadow_base = k->shadow_base;
  memcpy(k->shadow_base, cont_shadow(k), k->shadow_size * sizeof(val));
  memcpy(k->top, k->data, k->base - k->top);
  longjmp(k->regs, 1);
}

static NOINLINE UNUSED _Noreturn void restore(val c, val v) {
  cont *k = c;
  char *here = __builtin_frame_address(0);
  self.restored = v;
  if (here > k->top - 256) { /* do not overwrite our own frame */
    volatile char *p = alloca(here - k->top + 512);
    p[0] = 0;
  }
  restore_stack(k);
}

static UNUSED void add_static(void *p, size_t size) {
  push(&gc.statics, (word)p);
  push(&gc.statics, size / sizeof(val));
}

#define STACK ((size_t)16 << 30)

static void *reserve(size_t n) {
  void *p = mmap(0, n, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) pml_abort("cannot reserve memory");
  return p;
}

/* {5 Parallel lazy values} */

/* Can a waiting worker start a task? Called with the mutex. */
static void set_hungry(void) {
  __atomic_store_n(&world.hungry, world.idle && world.active < world.max_active,
                   __ATOMIC_SEQ_CST);
}

/* A new task, that any thread can take. */
static UNUSED inline void spawn(val v) {
  if (world.nb == 1) return;
  long n = self.last;
  if (n - __atomic_load_n(&self.first, __ATOMIC_ACQUIRE) >= TASKS) return;
  self.tasks[n & (TASKS - 1)] = v;
  __atomic_store_n(&self.last, n + 1, __ATOMIC_SEQ_CST);
  if (__atomic_load_n(&world.hungry, __ATOMIC_SEQ_CST)) {
    pthread_mutex_lock(&world.mutex);
    world.hungry = 0;
    pthread_cond_signal(&world.work);
    pthread_mutex_unlock(&world.mutex);
  }
}

static UNUSED inline int take_task(val v) {
  val old = UNIT;
  if (world.nb == 1) return 1;
  if (!__atomic_compare_exchange_n(F(v) + 1, &old, RUNNING, 0, __ATOMIC_ACQ_REL,
                                   __ATOMIC_ACQUIRE)) return 0;
  self.stolen = UNIT;
  long n = self.last - 1;
  if (self.tasks[n & (TASKS - 1)] == v
      && n >= __atomic_load_n(&self.first, __ATOMIC_ACQUIRE))
    __atomic_store_n(&self.last, n, __ATOMIC_RELEASE);
  return 1;
}

/* The oldest task of a thread. Called with the mutex. */
static val steal(void) {
  THREADS(t)
    while (t->first < __atomic_load_n(&t->last, __ATOMIC_SEQ_CST)) {
      val v = t->tasks[t->first & (TASKS - 1)];
      __atomic_store_n(&t->first, t->first + 1, __ATOMIC_RELEASE);
      if (v && STATE(v) == UNIT) return v;
    }
  return UNIT;
}

/* Wait for the result of a task taken by another thread. A worker can take the place
   of this thread in the meantime. */
static NOINLINE UNUSED val wait_task(val v, val *top) {
  if (v == self.stolen) { self.stolen = UNIT; return UNIT; }
  for (int i = 0; i < 1000; i++) if (IS_DONE(v)) return F(v)[2];
  pthread_mutex_lock(&world.mutex);
  top[0] = v;
  top[1] = FRAME(1);
  stop(top + 2);
  world.active--;
  set_hungry();
  if (world.hungry) pthread_cond_signal(&world.work);
  for (;;) {
    val s = STATE(top[0]);
    if (s == DONE) break;
    if (s == WAITED || __atomic_compare_exchange_n(F(top[0]) + 1, &s, WAITED, 0,
                                         __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
      pthread_cond_wait(&world.done, &world.mutex);
  }
  restart();
  world.active++;
  set_hungry();
  val r = F(top[0])[2];
  pthread_mutex_unlock(&world.mutex);
  return r;
}

static UNUSED void *worker(void *arg) {
  int id = (int)(intptr_t)arg;
  self.stack = self.shadow_base = reserve(STACK);
  self.tasks = calloc(TASKS, sizeof(val));
  pthread_mutex_lock(&world.mutex);
  world.threads[id] = &self;
  world.idle++;
  stop(self.stack);
  pthread_cond_signal(&world.all_stopped);
  for (;;) {
    val v;
    for (;;) {
      if (world.stopping) pthread_cond_wait(&world.resume, &world.mutex);
      else {
        set_hungry();
        if (world.hungry && (v = steal())) break;
        pthread_cond_wait(&world.work, &world.mutex);
      }
    }
    world.stopped--;
    world.idle--;
    world.active++;
    world.started++;
    set_hungry();
    if (world.hungry) pthread_cond_signal(&world.work);
    self.stolen = v;
    pthread_mutex_unlock(&world.mutex);
    ((fun)F(v)[0])(UNIT, v, self.stack);
    self.stolen = UNIT;
    pthread_mutex_lock(&world.mutex);
    stop(self.stack);
    world.idle++;
    world.active--;
  }
  return 0;
}

/* There are more workers than processors, to replace those which wait. */
static UNUSED void start_workers(int n) {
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
  set_heap(gc.active);
  set_hungry();
  pthread_mutex_unlock(&world.mutex);
}

static void stats(void) {
  fprintf(stderr,
          "minor GC: %ld, %.3fs; major GC: %ld, %.3fs; longest pause: %.2fms\n"
          "allocated: %.1fM words, visited: %.2f%%, promoted: %.2f%%; "
          "greatest minor heap: %zuK; copied: %.2f%%, full: %ld\n",
          gc.minors, gc.minor_time, gc.majors, gc.major_time,
          gc.max_pause * 1e3, gc.allocated * 1e-6,
          100. * gc.seen / (gc.allocated + 1),
          100. * gc.promoted / (gc.allocated + 1), gc.max_minor >> 10,
          100. * gc.copied / (gc.allocated + 1), gc.fulls);
  if (world.nb > 1)
    fprintf(stderr, "processors: %d, tasks started by workers: %ld\n",
            world.max_active, world.started);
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

/* Recursive functions may need a lot of stack. */
static UNUSED val *pml_init(char **argv) {
  const rlim_t want = STACK;
  struct rlimit r;
  if (!getenv("PML_STACK") && getrlimit(RLIMIT_STACK, &r) == 0
      && r.rlim_cur != RLIM_INFINITY && r.rlim_cur < want) {
    r.rlim_cur = r.rlim_max == RLIM_INFINITY || r.rlim_max > want ? want : r.rlim_max;
    setenv("PML_STACK", "1", 1);
    if (setrlimit(RLIMIT_STACK, &r) == 0) execv("/proc/self/exe", argv);
  }
  gc.nb = option("heaps", 2);
  gc.size[0] = gc.size[1] = option("size", 256) << 10;
  if (gc.nb == 3) gc.size[1] = gc.size[2] = option("static", gc.size[0] >> 10) << 10;
  gc.current = 1;
  gc.stress = option("stress", 0);
  gc.dynamic = option("dynamic", 1);
  gc.threshold = option("threshold", 30) * 1e-3;
  gc.min = option("min", 256) << 10;
  gc.max = option("max", 8 << 10) << 10;
  gc.reserved = (size_t)1 << 30;
  int threads = 1;
#ifdef PARALLEL
  const char *workers = getenv("PML_WORKERS");
  world.max_active = workers ? atoi(workers) : (int)sysconf(_SC_NPROCESSORS_ONLN);
  if (world.max_active < 1) world.max_active = 1;
  if (world.max_active > MAX_THREADS / 2) world.max_active = MAX_THREADS / 2;
  if (world.max_active > 1) threads = 4 * world.max_active;
  if (threads > MAX_THREADS) threads = MAX_THREADS;
#endif
  gc.span = threads * gc.reserved;
  for (int i = 0; i < 3; i++) gc.heap[i] = i ? gc.heap[i - 1] + gc.span : reserve(3 * gc.span);
  gc.sp = gc.heap[1];
  gc.max_minor = gc.size[gc.nb - 1];
  self.stack = self.shadow_base = reserve(STACK + PAGE);
  mprotect((char *)self.stack + STACK, PAGE, PROT_NONE);
  world.threads[0] = &self;
  set_heap(0);
#ifdef PARALLEL
  if (threads > 1) start_workers(threads);
#endif
  if (option("stats", 0)) atexit(stats);
  return self.stack;
}
