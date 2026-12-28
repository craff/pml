/* Runtime of the programs compiled by PML. It is compiled to LLVM and linked with the
   program, whose values are in the native stack. */
#include <setjmp.h>
#include <stddef.h>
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
#include <sched.h>

/* Values are pointers to blocks, or odd integers for constructors without
   argument. Dead values and the empty record are UNIT. See GC.md. */
typedef void *val;
typedef uintptr_t word;
#define F(v) ((val *)(v))
#define UNIT ((val)0)
#define ATOM(n) ((val)(intptr_t)(2 * (n) + 1))
#define IS_ATOMIC(v) ((intptr_t)(v) & 1)

/* The word before a block: odd, or the new address of the block. */
#define MARK 2                /* visited by the minor GC, in the active heap */
#define COLOR 4               /* see [major.color] */
#define KIND(w) ((w) & 56)
#define VALUES 0              /* the values, and then the raw words */
#define SKIP 8                /* closure: address of the code, and values */
#define CONT 16               /* continuation */
#define STATIC 24             /* constant closure */
#define LAZY 32               /* code, state, result, and values used by the code */
#define ARRAY 40              /* see [Arrays] */
/* Then: 10 bits for the number of values, 6 bits for the number of raw words, 8 bits
   that say which ones of the first raw words are values, and 32 bits for the index of
   the constructor. A continuation only has a size. */
#define NB_VALUES(w) ((w) >> 8 & 1023)
#define NB_RAWS(w) ((w) >> 18 & 63)
#define MASK(w) ((w) >> 24 & 255)
#define WSIZE(w)                                                                    \
  (KIND(w) == CONT ? (w) >> 8 : KIND(w) == ARRAY ? (w) >> 20                        \
                                                 : NB_VALUES(w) + NB_RAWS(w))
#define FIRST(w) (KIND(w) != VALUES)        /* position of the first value */
#define LAST(w) (FIRST(w) + NB_VALUES(w))   /* position after the last one */
#define W(v) (((word *)(v))[-1])

/* {5 Arrays} */

/* An array contains the number of elements, possibly the first index (otherwise this is
   0), and the elements. After the first byte, its header has two flags, 4 bits for the
   representation of the elements, 4 for the one of the indexes, and the number of words. */
#define HAS_VALUES(w) ((w) >> 8 & 1)
#define START(w) (1 + ((w) >> 9 & 1))       /* position of the first element */
#define REPR(w) ((w) >> 12 & 15)            /* 0: values, 1 to 8: type of the integers */
#define INDEX(w) ((w) >> 16 & 15)           /* 1 to 8: type of the indexes */
#define BOXED 15                            /* values, or blocks with an integer */
#define REPR_BITS(r) ((r) == 0 || (r) == BOXED ? 64 : 8L << (((r) - 1) >> 1))
#define NUMBER 64                           /* flag of a block with an integer */

/* tests/gc/pause.h changes these definitions. */
#ifndef GC_TEST
#define GC_TEST 0
#define PAUSE() ((void)0)
#endif

#define LOAD(p) (PAUSE(), __atomic_load_n(p, __ATOMIC_ACQUIRE))
#define SET(p, v) (PAUSE(), __atomic_store_n(p, v, __ATOMIC_RELEASE))
#define CAS(p, old, v)                                                              \
  (PAUSE(), __atomic_compare_exchange_n(p, old, v, 0, __ATOMIC_SEQ_CST,             \
                                        __ATOMIC_ACQUIRE))
#define FENCE() (PAUSE(), __atomic_thread_fence(__ATOMIC_SEQ_CST), PAUSE())

#ifdef PARALLEL
#define LOCAL __thread
#else
#define LOCAL
#endif

#define NOINLINE __attribute__((noinline))
#define LIKELY(b) __builtin_expect(!!(b), 1)

NOINLINE _Noreturn void pml_abort(const char *msg) {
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

static int compare_pairs(const void *a, const void *b) {
  const word *p = a, *q = b;
  return p[0] != q[0] ? (p[0] < q[0] ? -1 : 1) : (p[1] > q[1]) - (p[1] < q[1]);
}
/* Remove the duplicates in a stack of pairs. */
static void unique_pairs(stack *s) {
  size_t n = 0;
  qsort(s->data, s->nb / 2, 2 * sizeof(word), compare_pairs);
  for (size_t i = 0; i < s->nb; i += 2) {
    if (n && !compare_pairs(s->data + i, s->data + n - 2)) continue;
    s->data[n++] = s->data[i];
    s->data[n++] = s->data[i + 1];
  }
  s->nb = n;
}

#define CLASSES 34            /* sizes of the small blocks of the major heap */

/* Frame of a function compiled by LLVM, where it calls the next one: return address of
   this call, stack pointer and frame pointer. */
typedef struct { word pc; char *sp, *fp; } frame;

typedef struct thread thread;

/* A stack, with what it computes. It always belongs to the same thread. */
typedef struct fiber {
  int id;
  thread *thread;
  void *sp;                   /* when it does not run */
  char *base;                 /* bottom of the stack for [save] */
  val root;                   /* another value that the GC must visit: the lazy value
                                 whose result is needed, when it waits */
  struct fiber *runner;       /* it computes this lazy value */
  struct fiber *waiters;      /* they wait for lazy values computed by this one */
  struct fiber *next;         /* in [waiters], or in [ready] or [unused] of its thread */
  struct fiber *link;         /* next one of the same thread */
  frame last_frame;           /* the last one, when it stops */
  /* see [visit_stack] */
  char *seen_sp, *old_sp;
  word real;
  char *seen_fp;
  int stride;
  stack codes;                /* functions of its tasks, for [trace] */
} fiber;

/* State of a thread. */
struct thread {
  char *hp, *limit;           /* allocation in the active heap. [hp] is only up to date
                                 in the functions that may do a GC */
  char *start;                /* of the active heap */
  size_t size;                /* of the active heap, in bytes */
  int id;
  int active, static_;        /* its minor heaps, or -1 */
  word horizon;               /* see [heaps] */
  val restored;
  fiber *run;                 /* the one that runs */
  fiber *fibers;              /* all of them */
  /* protected by [world.mutex] */
  fiber *ready, **last_ready; /* they have the result they waited for */
  fiber *unused;              /* they have finished their task */
  int waiting;                /* number of fibers that wait */
  val array, element;         /* results of [pml_fit] */
  int sleeping;               /* it needs a task or a result */
  int victim;                 /* where it tries to steal first */
  pthread_cond_t wake;
  word *free[CLASSES];        /* free blocks of the major heap */
  stack todo;                 /* blocks to visit */
  stack grey;                 /* lazy values of the major heap with a young result */
  stack results;              /* their new results */
  stack fields;               /* major blocks, and positions of their young fields */
  size_t max_fields;          /* length of [fields] that needs a search of duplicates */
  stack lazys;                /* constant lazy values that have been computed */
  val *tasks;                 /* circular list of tasks */
  long first, last;           /* only the thread itself changes [last] */
  val stolen;                 /* task that this thread tries to take */
  int stopped;                /* it waits: another thread can do its GC */
  int busy;                   /* another thread is doing its GC */
  int private;                /* its GC is running, and only visits its own blocks:
                                 no other thread can start to use them */
  int alone;                  /* no other thread visits the same blocks */
  int collecting;             /* it collects the heaps of all the threads */
  struct { size_t size; double rate; } sizes[3]; /* the last collections */
  long minors;
  size_t promoted, allocated, seen, max_minor;
  size_t counted;             /* part of [promoted] added to [major.used] */
  double minor_time, max_pause;
};

static LOCAL thread self;

static struct {
  int nb;                     /* number of minor heaps for each thread, 1 or 2 */
  size_t min, max;            /* limits for the size of a minor heap */
  size_t first_size;
  int dynamic, stress;
  double threshold;           /* no growth below this rate */
  stack statics;              /* arrays of values: address, size */
  int sync;                   /* no thread for the major GC */
  int snapshot;               /* the collection finds the roots of the major GC */
  long stops;
  double max_pause, wait_time;
  long max_waiting;           /* greatest number of fibers that wait in a thread. Another
                                 thread cannot help it to continue them, so it must not
                                 start too many tasks */
} gc;

/* Events, written in the file PML_TRACE at the end: see bench/trace.py. */
#define EVENTS (1 << 22)
static struct event { double time; int id; char kind; word code; } *events;
static long nb_events;

static double now(void);
static void trace_code(int id, char kind, word code) {
  if (LIKELY(!events)) return;
  long i = __atomic_fetch_add(&nb_events, 1, __ATOMIC_RELAXED);
  if (i < EVENTS) events[i] = (struct event){ now(), id, kind, code };
}
static void trace(int id, char kind) { trace_code(id, kind, 0); }

static void write_trace(void) {
  FILE *f = fopen(getenv("PML_TRACE"), "w");
  trace(0, 't');
  if (!f) return;
  for (long i = 0; i < nb_events && i < EVENTS; i++)
    if (events[i].kind == 'C')
      fprintf(f, "%.7f %d C %lx\n", events[i].time, events[i].id, (long)events[i].code);
    else fprintf(f, "%.7f %d %c\n", events[i].time, events[i].id, events[i].kind);
  fclose(f);
}

#define TASKS 1024            /* a power of 2 */
#define MAX_THREADS 256
#define MAX_WAITING 256       /* for the option [waiting] */

static struct {
  thread *threads[MAX_THREADS];
  int nb;                     /* number of threads */
  /* protected by [mutex] */
  fiber *fibers[MAX_THREADS * (MAX_WAITING + 1)];
  int nb_fibers;
  int stopped;                /* number of threads that wait */
  int stopping;               /* a thread collects all the heaps, or waits for it */
  int hungry;                 /* number of threads that sleep */
  int copying;                /* number of threads that copy blocks (atomic) */
  int waiting;                /* number of threads that wait for them (atomic) */
  long started;               /* number of tasks started by the workers */
  pthread_mutex_t mutex;
  pthread_cond_t all_stopped, resume;
} world = { .nb = 1,
            .mutex = PTHREAD_MUTEX_INITIALIZER,
            .all_stopped = PTHREAD_COND_INITIALIZER,
            .resume = PTHREAD_COND_INITIALIZER };

#define THREADS(t) \
  for (int t##_ = 0; t##_ < world.nb; t##_++) \
    for (thread *t = world.threads[t##_]; t; t = 0)

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}

/* {5 Minor heaps} */

/* A thread uses some of its [SLOTS] heaps. After a collection, the static heap is
   retired: other threads may still use its blocks. The dates are numbers of retired
   heaps. A thread or a heap with the horizon [h] may only contain the address of
   minor heaps retired after [h], or not retired. */
#define SLOTS 8
#define REGION ((size_t)1 << 30)
#define NEVER (~(word)0)
enum { FREE, USED, RETIRED };
static struct {
  char *base;
  size_t total;
  /* protected by [world.mutex] */
  word clock;
  stack retired;
  char state[SLOTS * MAX_THREADS];
  word date[SLOTS * MAX_THREADS]; /* when it was retired */
  word horizon[SLOTS * MAX_THREADS];
} heaps;

static inline int in_minor(val v) {
  return (word)v - (word)heaps.base < heaps.total;
}
static inline int heap_of(val v) { return ((word)v - (word)heaps.base) / REGION; }

/* Is it in a minor heap of another thread? */
static inline int foreign(val v) {
#ifdef PARALLEL
  return in_minor(v) && heap_of(v) / SLOTS != self.id;
#else
  return 0;
#endif
}

/* The mutex is already taken during a major GC. */
static void lock(void) {
  if (world.nb > 1 && !self.collecting) pthread_mutex_lock(&world.mutex);
}
static void unlock(void) {
  if (world.nb > 1 && !self.collecting) pthread_mutex_unlock(&world.mutex);
}

/* Free the retired heaps that nobody can read any more. */
static void release(void) {
  word h = NEVER;
  THREADS(t) if (t->horizon < h) h = t->horizon;
  if (h != NEVER)
    THREADS(t)
      if (t->static_ >= 0 && heaps.horizon[t->static_] < h)
        h = heaps.horizon[t->static_];
  /* [h] is the horizon of all that is kept: the last heaps are kept first */
  stack *s = &heaps.retired;
  size_t n = s->nb;
  while (n && heaps.date[s->data[n - 1]] >= h) {
    n--;
    if (heaps.horizon[s->data[n]] < h) h = heaps.horizon[s->data[n]];
  }
  for (size_t i = 0; i < n; i++) {
    heaps.state[s->data[i]] = FREE;
    if (GC_TEST) memset(heaps.base + s->data[i] * REGION, 0xaa, gc.max);
    else if (gc.stress) memset(heaps.base + s->data[i] * REGION, 0xaa, gc.min);
  }
  memmove(s->data, s->data + n, (s->nb - n) * sizeof(word));
  s->nb -= n;
}

static int free_slot(thread *t) {
  for (int i = t->id * SLOTS; i < (t->id + 1) * SLOTS; i++)
    if (heaps.state[i] == FREE) return i;
  return -1;
}

static void new_active(thread *t) {
  int i = free_slot(t);
  t->active = i;
  heaps.state[i] = USED;
  heaps.horizon[i] = NEVER;
  t->start = t->hp = heaps.base + i * REGION;
  if (t->size > t->max_minor) t->max_minor = t->size;
  SET(&t->limit, world.stopping && !self.collecting ? 0
      : gc.stress ? t->hp : t->hp + t->size);
}

/* This thread is about to use a block of the heap [i]. The result is false if it has to
   try again later. */
static int hold(int i) {
  if (world.threads[i / SLOTS]->private) return 0;
  word h = heaps.horizon[i];
  if (heaps.clock < h) h = heaps.clock;
  if (heaps.state[i] == RETIRED && heaps.date[i] < h) h = heaps.date[i];
  if (h < self.horizon) self.horizon = heaps.horizon[self.active] = h;
  return 1;
}

/* {5 Major heap} */

#define PAGE (1 << 16)
typedef struct page { struct page *next; word pad; word cells[]; } page;
typedef struct big { struct big *next; size_t size; word cells[]; } big;
enum { IDLE, MARKING, SWEEPING };
static struct {
  int phase;                  /* of the major GC (atomic) */
  word color;                 /* color of the living blocks, it changes at each cycle:
                                 only changed when the threads are stopped */
  size_t used, last;          /* in words, now (atomic) and after the last cycle */
  stack todo;                 /* blocks to visit */
  long cycles;
  double time;
  /* protected by [mutex] */
  word *free[CLASSES];        /* lists of free blocks, by their first one */
  page *pages[CLASSES];
  big *bigs;
  stack shaded;               /* values that have been removed from a block */
  int started;                /* the thread exists */
  pthread_mutex_t mutex;
  pthread_cond_t wake;
} major = { .mutex = PTHREAD_MUTEX_INITIALIZER, .wake = PTHREAD_COND_INITIALIZER };

/* A list of free blocks of the same page. The first word of a free block is even, and
   the one of the first block is the next list. */
static word *major_page(size_t n) {
  word *c = major.free[n];
  if (c) {
    major.free[n] = (word *)c[0];
    return c;
  }
  page *p = aligned_alloc(PAGE, PAGE);
  if (!p) pml_abort("out of memory");
  for (long i = (PAGE - sizeof(page)) / sizeof(word) / n - 1; i >= 0; i--) {
    word *d = p->cells + i * n;
    d[0] = 0;
    d[1] = (word)c;
    c = d;
  }
  p->next = major.pages[n];
  major.pages[n] = p;
  return c;
}

static val major_alloc(size_t size) {
  size_t n = size + 1;
  word *c;
  if (n < CLASSES) {
    c = self.free[n];
    if (!c) {
      pthread_mutex_lock(&major.mutex);
      c = major_page(n);
      pthread_mutex_unlock(&major.mutex);
    }
    self.free[n] = (word *)c[1];
  } else {
    big *b = malloc(sizeof(big) + n * sizeof(word));
    if (!b) pml_abort("out of memory");
    b->size = n;
    c = b->cells;
    c[0] = 0;
    pthread_mutex_lock(&major.mutex);
    b->next = major.bigs;
    major.bigs = b;
    pthread_mutex_unlock(&major.mutex);
  }
  return c + 1;
}

/* Give back a small block just allocated. A big one waits for the major GC. */
static void major_free(val v, size_t size) {
  word *c = (word *)v - 1;
  if (size + 1 >= CLASSES) return;
  c[0] = 0;
  c[1] = (word)self.free[size + 1];
  self.free[size + 1] = c;
}

/* {5 Continuations} */

/* The stack is copied between [save] and the enclosing [delim], and copied back at the
   same address by [restore]. */
typedef struct {
  jmp_buf regs;
  char *top, *base;
  frame last_frame;
  char data[];
} cont;

/* The code of the parallel values. The other lazy values are not in the trace: there may
   be one for each cell of a stream. */
static word parallel_codes[64];

static int is_parallel(word code, int add) {
  for (int i = 0; i < 64; i++) {
    word c = LOAD(parallel_codes + i);
    if (!c && !add) return 0;
    if (!c && CAS(parallel_codes + i, &c, code)) return 1;
    if (c == code) return 1;
  }
  return 0;
}

/* The current task of this thread, given by the address of its code, or 0. */
static NOINLINE void trace_task(void) {
  stack *s = &self.run->codes;
  trace_code(self.id, 'C', s->nb ? s->data[s->nb - 1] : 0);
}
static NOINLINE void start_task(word code) {
  if (is_parallel(code, 0)) { push(&self.run->codes, code); trace_task(); }
}
static NOINLINE void end_task(word code) {
  stack *s = &self.run->codes;
  if (s->nb && s->data[s->nb - 1] == code) { s->nb--; trace_task(); }
}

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
  return w & 1 ? v : (val)w;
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

/* {5 Colors of the major heap} */

/* Is it a block of the major heap which is not visited yet in this cycle? */
static inline int is_white(val v) {
  if (IS_ATOMIC(v) || !v || in_minor(v)) return 0;
  word w = LOAD(&W(v));
  return (w & COLOR) != major.color && KIND(w) != STATIC;
}

/* Only the thread of the major GC, or the one that stopped the others, gives a color
   to a block. A lazy block can be changed by [forget] at the same time. */
static void mark(val v) {
  if (!is_white(v)) return;
  word w = LOAD(&W(v));
  if (KIND(w) == LAZY) while (!CAS(&W(v), &w, w ^ COLOR));
  else W(v) = w ^ COLOR;
  push(&major.todo, (word)v);
}

/* What was reachable at the beginning of the cycle must be visited: this is called
   before the program removes [v] from a block of the major heap. */
static void shade(val v) {
  if (LOAD(&major.phase) != MARKING || !is_white(v)) return;
  pthread_mutex_lock(&major.mutex);
  push(&major.shaded, (word)v);
  pthread_mutex_unlock(&major.mutex);
}

/* {5 Visit of the blocks} */

/* New address of [v], in a collection of the heaps of [t]. The blocks of the active
   heap do not move, except those that a block of the major heap contains: [deep].
   Only the result of a lazy value of the major heap may be in a minor heap. */
static val visit(thread *t, val v, int deep) {
  if (IS_ATOMIC(v) || !v) return v;
  if (!in_minor(v)) {
    if (gc.snapshot) mark(v);
    return v;
  }
  /* Another thread has written the result of a lazy value that has just been copied in
     the major heap. It is in its own list [grey], and its heap may be freed at any
     time. */
  if (t->horizon == NEVER && heap_of(v) / SLOTS != t->id) return v;
  word w = LOAD(&W(v));
  for (;;) {
    if (!(w & 1)) {
      if (gc.snapshot) mark((val)w);
      return (val)w;
    }
    if (!deep && gc.nb == 2 && heap_of(v) == t->active) {
      if (w & MARK) return v;
      if (self.alone) W(v) = w | MARK;
      else if (!CAS(&W(v), &w, w | MARK)) continue;
      push(&self.todo, (word)v);
      return v;
    }
    size_t n = WSIZE(w);
    val c = major_alloc(n);
    W(c) = (w & ~(word)MARK) | major.color;
    if (KIND(w) == LAZY) {
      val s = STATE(v);       /* read before the result */
      memcpy(c, v, n * sizeof(val));
      F(c)[1] = s;
    } else memcpy(c, v, n * sizeof(val));
    if (self.alone) W(v) = (word)c;
    else {
      if (!CAS(&W(v), &w, (word)c)) { major_free(c, n); continue; }
      if (KIND(w) == LAZY) { FENCE(); transfer(v, c); }
    }
    self.promoted += n + 1;
    push(&self.todo, (word)c);
    return c;
  }
}

/* LLVM gives a table with the return address of each call where a GC is possible, the
   size of the frame, and the position of the values from the stack pointer. There is a
   mask for each 64 words. */
extern char __LLVM_StackMaps[] __attribute__((weak));
typedef struct { word pc, size, nb; word *masks, mask; } site;
static struct { site *data; word max; } sites;

static inline site *find_site(word pc) {
  if (!pc) return 0;
  for (word i = pc * 0x9E3779B97F4A7C15 >> 32;; i++) {
    site *s = sites.data + (i & (sites.max - 1));
    if (s->pc == pc) return s;
    if (!s->pc) return 0;
  }
}

#if defined(__x86_64__)
#define SP 7
#define CALLER_SP() ((char *)__builtin_frame_address(0) + 16)
#define RETURN_SLOT(f, s) ((word *)((f).sp + (s)->size))
#elif defined(__aarch64__)
#define SP 31
#define CALLER_SP() ((char *)__builtin_sponentry())
#define RETURN_SLOT(f, s) ((word *)(f).fp + 1)
#endif

/* The format is described in https://llvm.org/docs/StackMaps.html. */
static void init_sites(void) {
  struct { uint8_t version, pad[3]; uint32_t funs, constants, records; } *h =
    (void *)__LLVM_StackMaps;
  sites.max = 1;
  if (!h) { sites.data = calloc(1, sizeof(site)); return; }
  if (h->version != 3) pml_abort("unknown version of the stack maps");
  while (sites.max < 2 * h->records + 1) sites.max *= 2;
  sites.data = calloc(sites.max, sizeof(site));
  word *fun = (word *)(h + 1);
  char *p = (char *)(fun + 3 * h->funs + h->constants);
#define ALIGN(p) ((char *)(((word)(p) + 7) & ~(word)7))
  for (uint32_t i = 0; i < h->funs; i++, fun += 3)
    for (word j = 0; j < fun[2]; j++) {
      site s = { .pc = fun[0] + *(uint32_t *)(p + 8), .size = fun[1] };
      int n = *(uint16_t *)(p + 14);
      struct { uint8_t kind, pad; uint16_t size, reg, pad2; int32_t pos; } *l =
        (void *)(p + 16);
      word max = 0;
      /* 3 constants, and then the position of the base of each value and its own one */
      for (int k = 4; k < n; k += 2) {
        if (l[k].kind != 3 || l[k].reg != SP || l[k].size != 8 || l[k].pos < 0)
          pml_abort("unexpected position in the stack maps");
        if (l[k].pos / 512u + 1 > max) max = l[k].pos / 512u + 1;
      }
      s.nb = max;
      if (max > 1) s.masks = calloc(max, sizeof(word));
      for (int k = 4; k < n; k += 2)
        *(max > 1 ? s.masks + l[k].pos / 512 : &s.mask) |=
          (word)1 << l[k].pos / 8 % 64;
      word k = s.pc * 0x9E3779B97F4A7C15 >> 32;
      while (sites.data[k & (sites.max - 1)].pc) k++;
      sites.data[k & (sites.max - 1)] = s;
      p = ALIGN(l + n);
      p = ALIGN(p + 4 + 4 * *(uint16_t *)(p + 2));
    }
}

/* The frame of the function that called the one of [f]. [d] is added to the addresses,
   to read the copy of a stack. */
static inline frame caller(frame f, site *s, ptrdiff_t d) {
  frame c = { *(word *)((char *)RETURN_SLOT(f, s) + d), 0, 0 };
#if defined(__x86_64__)
  c.sp = f.sp + s->size + 8;
#else
  c.sp = f.sp + s->size;
  c.fp = *(char **)(f.fp + d);
#endif
  return c;
}

/* Execute the code for all the addresses [x] of the values of a frame. */
#define VALUES_OF(s, sp, x, code)                                                      \
  for (word i_ = 0; i_ < (s)->nb; i_++)                                             \
    for (word m_ = (s)->nb > 1 ? (s)->masks[i_] : (s)->mask; m_; m_ &= m_ - 1) {    \
      val *x = (val *)(sp) + 64 * i_ + __builtin_ctzl(m_);                          \
      code;                                                                         \
    }

/* The collections do not visit again the frames that did not run since
   [gc.nb] of them, because their values are in the major heap. The stack pointer of a
   frame is at least [fib->seen_sp] if it did not run since the last collection, and
   [fib->old_sp] if it did not have to be visited. To know it, the return address to the
   first frame after [fib->seen_sp] is replaced by [pml_stub], which moves the limit. The
   real one is in [fib->real], or 0. The position of this address may change in a tail
   call. */
#define NOWHERE ((char *)~(word)0)
extern char pml_stub[];

/* Where the return address is replaced. */
static word *stub_slot(fiber *fib) {
  if (!fib->real) return 0;
  frame f = fib->last_frame;
  for (;;) {
    site *s = find_site(f.pc);
    if (!s) pml_abort("the limit of the frames is lost");
    if (*RETURN_SLOT(f, s) == (word)pml_stub) return RETURN_SLOT(f, s);
    f = caller(f, s, 0);
  }
}

static void remove_stub(fiber *fib) {
  word *slot = stub_slot(fib);
  if (slot) *slot = fib->real;
  fib->real = 0;
}

/* All the frames must be visited. */
static void forget_frames(fiber *fib) {
  remove_stub(fib);
  fib->seen_sp = fib->old_sp = NOWHERE;
}

/* Put the limit at the frame that called the one of [f]. */
static void set_limit(fiber *fib, frame f, site *s) {
  frame c = caller(f, s, 0);
  if (!find_site(c.pc)) { fib->seen_sp = fib->old_sp = NOWHERE; return; }
  fib->real = c.pc;
  *RETURN_SLOT(f, s) = (word)pml_stub;
  fib->seen_sp = c.sp;
  fib->seen_fp = c.fp;
  if (fib->old_sp < fib->seen_sp) fib->old_sp = fib->seen_sp;
}

/* The program returns to the frame of the limit. The result is its address. */
__attribute__((used)) word pml_move_limit(void) {
  fiber *fib = self.run;
  word pc = fib->real;
  frame f = { pc, fib->seen_sp, fib->seen_fp };
  fib->real = 0;
  for (int i = 0; i < fib->stride; i++) {
    frame c = caller(f, find_site(f.pc), 0);
    if (!find_site(c.pc)) break;
    f = c;
  }
  if (fib->stride < 256) fib->stride = 2 * fib->stride + 1;
  set_limit(fib, f, find_site(f.pc));
  return pc;
}

/* It keeps the registers that contain the result of a function. */
#if defined(__x86_64__)
__asm__(".text\n.globl pml_stub\npml_stub:\n"
        "push %rbp\nmov %rsp, %rbp\npush %rax\npush %rdx\nand $-16, %rsp\n"
        "call pml_move_limit\nmov %rax, %r11\n"
        "mov -8(%rbp), %rax\nmov -16(%rbp), %rdx\nmov %rbp, %rsp\npop %rbp\n"
        "jmp *%r11\n");
#else
__asm__(".text\n.globl pml_stub\npml_stub:\n"
        "stp x0, x1, [sp, #-16]!\nbl pml_move_limit\nmov x16, x0\n"
        "ldp x0, x1, [sp], #16\nbr x16\n");
#endif

static void visit_stack(thread *t, fiber *fib) {
  frame f = fib->last_frame;
  site *s, *last = find_site(f.pc);
  char *end = gc.snapshot ? NOWHERE : fib->old_sp;
  SET(&fib->root, visit(t, fib->root, 0));
  if (!last) return;
  remove_stub(fib);
  while (f.sp < end && (s = find_site(f.pc))) {
    VALUES_OF(s, f.sp, x, *x = visit(t, *x, 0));
    f = caller(f, s, 0);
  }
  fib->old_sp = gc.nb == 2 ? fib->seen_sp : 0;
  fib->stride = 0;
  set_limit(fib, fib->last_frame, last);
}

/* All the frames of the copy of a continuation are visited: another thread may have
   been changing them during the copy. */
static void visit_cont(thread *t, cont *k, int copy) {
  frame f = k->last_frame;
  ptrdiff_t d = k->data - k->top;
  for (site *s; f.sp < k->base && (s = find_site(f.pc)); f = caller(f, s, d))
    VALUES_OF(s, f.sp + d, x, *x = visit(t, *x, copy));
}

static void mark_cont(cont *k) {
  frame f = k->last_frame;
  ptrdiff_t d = k->data - k->top;
  for (site *s; f.sp < k->base && (s = find_site(f.pc)); f = caller(f, s, d))
    VALUES_OF(s, f.sp + d, x, mark(*x));
}

/* Visit what the blocks contain. */
static inline void visit_field(thread *t, val v, word w, size_t i, int minor, int deep) {
  int result = KIND(w) == LAZY && i == 2;
  val x = LOAD(F(v) + i);
  val y = visit(t, x, deep || !(minor || result));
  if (x != y) SET(F(v) + i, y);
  if (result && !minor && !IS_ATOMIC(y) && y && in_minor(y)) push(&t->grey, (word)v);
}

static void visit_blocks(thread *t, int deep) {
  while (self.todo.nb) {
    val v = (val)self.todo.data[--self.todo.nb];
    word w = LOAD(&W(v));
    if (!(w & 1)) w = LOAD(&W(w)); /* another thread has copied it */
    int minor = in_minor(v);
    self.seen += WSIZE(w) + 1;
    if (KIND(w) == CONT) {
      visit_cont(t, v, !minor);
      continue;
    }
    if (KIND(w) == ARRAY) {
      if (HAS_VALUES(w))
        for (size_t i = START(w); i < WSIZE(w); i++) visit_field(t, v, w, i, minor, deep);
      continue;
    }
    for (size_t i = FIRST(w); i < LAST(w); i++) visit_field(t, v, w, i, minor, deep);
    size_t i = LAST(w);
    for (word m = MASK(w); m; m >>= 1, i++)
      if (m & 1) visit_field(t, v, w, i, minor, deep);
  }
}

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
      for (long i = (PAGE - sizeof(page)) / sizeof(word) / n - 1; i >= 0; i--) {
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
  long n = 0;
  val old[TASKS];
  memcpy(old, t->tasks, sizeof(old));
  for (long i = t->first; i < t->last; i++) {
    val v = old[i & (TASKS - 1)];
    if (STATE(resolve(v)) == UNIT) t->tasks[n++] = v;
  }
  memset(t->tasks + n, 0, (TASKS - n) * sizeof(val));
  t->first = 0;
  t->last = n;
}

/* Search of the best size by trichotomy, from the last three collections. [size] is
   the size of the heap that has just been filled, and [rate] the number of visited
   words divided by the number of allocated words. */
static size_t trichotomy(thread *t, size_t size, double rate) {
  t->sizes[2] = t->sizes[1];
  t->sizes[1] = t->sizes[0];
  t->sizes[0].size = size;
  t->sizes[0].rate = rate;
  size_t s;
  if (rate < gc.threshold) s = size - size / 4;
  else {
    int lo = 0, hi = 0, best = 0;
    for (int i = 1; i < 3; i++) {
      if (!t->sizes[i].size) continue;
      if (t->sizes[i].size < t->sizes[lo].size) lo = i;
      if (t->sizes[i].size > t->sizes[hi].size) hi = i;
      double a = t->sizes[i].rate, b = t->sizes[best].rate;
      int larger = t->sizes[i].size > t->sizes[best].size;
      if (a < b * 0.9 || (a < b * 1.1 && !larger)) best = i;
    }
    size_t l = t->sizes[lo].size, h = t->sizes[hi].size, b = t->sizes[best].size;
    if (b == h) s = 2 * h;
    else if (b == l) s = l / 2;
    else s = h - b > b - l ? (h + b) / 2 : (b + l) / 2;
  }
  if (s < gc.min) s = gc.min;
  if (s > gc.max) s = gc.max;
  return s;
}

/* A thread that has seen the copy of a block must not use it before what it contains
   is copied too, maybe by other threads: it waits until nobody copies, and no new copy
   starts in the meantime. A thread never waits when it copies. A private collection does
   not see unfinished copies, and nobody sees its own ones. */
static void wait_copies(void) {
  if (self.alone) return;
  FENCE();
  if (!LOAD(&world.copying)) return;
  __atomic_add_fetch(&world.waiting, 1, __ATOMIC_SEQ_CST);
  while (__atomic_load_n(&world.copying, __ATOMIC_SEQ_CST)) sched_yield();
  __atomic_sub_fetch(&world.waiting, 1, __ATOMIC_SEQ_CST);
}

static void end_copies(void) {
  if (self.alone) return;
  __atomic_sub_fetch(&world.copying, 1, __ATOMIC_SEQ_CST);
  wait_copies();
}
static void start_copies(void) {
  if (self.alone) return;
  for (;;) {
    __atomic_add_fetch(&world.copying, 1, __ATOMIC_SEQ_CST);
    if (!__atomic_load_n(&world.waiting, __ATOMIC_SEQ_CST)) return;
    __atomic_sub_fetch(&world.copying, 1, __ATOMIC_SEQ_CST);
    while (LOAD(&world.waiting)) sched_yield();
  }
}

/* Collect the minor heaps of [t]: this thread or a stopped one. The other threads
   can run, and do the same. During a major GC, [new_active] is done later. */
static void collect(thread *t, size_t need) {
  double start = now();
  trace(self.id, 'G');
  size_t from = t->hp - t->start, seen = self.seen;
  long nb_tasks = 0;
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
  start_copies();
  for (fiber *f = t->fibers; f; f = f->link) visit_stack(t, f);
  t->restored = visit(t, t->restored, 0);
  for (long i = 0; i < nb_tasks; i++) tasks[i] = visit(t, tasks[i], 0);
  if (world.nb == 1)
    for (size_t i = 0; i < gc.statics.nb; i += 2) {
      val *p = (val *)gc.statics.data[i];
      for (size_t j = 0; j < gc.statics.data[i + 1]; j++) p[j] = visit(t, p[j], 0);
    }
  for (size_t i = 0; i < t->fields.nb; i += 2) {
    val *u = (val *)t->fields.data[i];
    size_t j = t->fields.data[i + 1];
    u[j] = visit(t, u[j], 0);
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
  end_copies();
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
    t->size = trichotomy(t, t->size,
                         (double)(self.seen - seen) * sizeof(val) / (from + 1));
  while (t->size < need) t->size *= 2;
  if (t->size > REGION) pml_abort("block too big");
  t->minors++;
  t->allocated += from / sizeof(val);
  __atomic_add_fetch(&major.used, self.promoted - self.counted, __ATOMIC_RELAXED);
  self.counted = self.promoted;
  lock();
  for (long i = t->first; i < t->last; i++) t->tasks[i] = tasks[i];
  int old = gc.nb == 2 ? t->static_ : t->active;
  heaps.state[old] = RETIRED;
  heaps.date[old] = heaps.clock++;
  push(&heaps.retired, old);
  if (gc.nb == 2) t->static_ = t->active;
  t->horizon = NEVER;
  if (t->private)             /* the other threads could not take these tasks */
    for (long i = t->first; i < t->last && world.hungry; i++) wake_one();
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
  start_copies();
  v = visit(&self, v, 1);
  visit_blocks(&self, 1);
  end_copies();
  return v;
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
  THREADS(t) new_active(t);
  if (is_major) end_snapshot();
  world.stopping = 0;
  self.collecting = 0;
  self.stopped = 0;
  world.stopped--;
  pthread_cond_broadcast(&world.resume);
  double pause = now() - start;
  if (pause > gc.max_pause) gc.max_pause = pause;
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
#ifdef PARALLEL
  if (STATE(v) != DONE) v = resolve(v);
#endif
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
    if (!foreign(r)) { wait_copies(); return r; }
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
  int copy = self.horizon != NEVER;
  if (STATE(v) != DONE) { v = resolve(v); copy = 1; }
  val r = LOAD(F(v) + 2);
  if (IS_ATOMIC(r) || !r) return r;
  if (foreign(r)) return foreign_result(v);
  if (copy && !in_minor(r)) wait_copies();
  return r;
#else
  return F(v)[2];
#endif
}

/* The result is in the major heap, or in a minor heap of the thread that writes it in
   its own block or in a block of the major heap. */
static void set_lazy(val v, val r) {
  for (;;) {
    val u = world.nb == 1 ? v : resolve(v), x = r;
    int minor = in_minor(u), young = !IS_ATOMIC(r) && r && in_minor(r);
    if (world.nb > 1 && !IS_ATOMIC(r) && r) {
      if (young ? foreign(r) || foreign(u) : 0) {
        x = promote(r);
        young = 0;
      } else if (!young && self.horizon != NEVER) wait_copies();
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
   [fields], which is only used with one thread. */
static void write_field(val u, long i, val r) {
  if (is_young(r) && (!in_minor(u) || foreign(r))) {
    if (world.nb > 1) r = promote(r);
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
  return world.nb > 1 && !IS_ATOMIC(v) && v ? promote(v) : v;
}

/* The functions that the program calls. The ones that may do a GC have the allocation
   pointer as first argument, and as first result. */
typedef struct { char *hp; val v; } result_hp;

#define ENTER(hp_)                                                                  \
  (self.hp = (hp_),                                                                 \
   self.run->last_frame = (frame){ (word)__builtin_return_address(0), CALLER_SP(),  \
                                   *(char **)__builtin_frame_address(0) })

NOINLINE __attribute__((cold)) char *pml_collect(char *hp, size_t need) {
  ENTER(hp);
  pml_gc(need);
  return self.hp;
}

int pml_full(char *hp, size_t n) {
  return __builtin_expect(hp + n > __atomic_load_n(&self.limit, __ATOMIC_RELAXED), 0);
}

char *pml_enter(char *base) {
  char *old = self.run->base;
  self.run->base = base;
  return old;
}
void pml_leave(char *old) { self.run->base = old; }
void pml_set_root(val v) { self.run->root = v; }
val pml_get_root(void) {
  val v = self.run->root;
  self.run->root = UNIT;
  return v;
}

/* The frame of this function is below the one of [pml_capture], which is copied
   entirely. */
static NOINLINE cont *new_cont(void) {
  char *top = __builtin_frame_address(0);
  size_t n = (self.run->base - top + sizeof(val) - 1) & ~(sizeof(val) - 1);
  size_t size = (sizeof(cont) + n) / sizeof(val) + 1;
  if (FULL(size + 1)) pml_gc((size + 1) * sizeof(val));
  cont *k = alloc_cont(size);
  k->top = top;
  k->base = self.run->base;
  k->last_frame = self.run->last_frame;
  return k;
}

NOINLINE result_hp pml_capture(char *hp) {
  __builtin_unwind_init();
  ENTER(hp);
  cont *k = new_cont();
  if (setjmp(k->regs)) return (result_hp){ self.hp, UNIT };
  memcpy(k->data, k->top, k->base - k->top);
  char *slot = (char *)stub_slot(self.run);
  if (slot && slot < k->base)
    *(word *)(k->data + (slot - k->top)) = self.run->real;
  return (result_hp){ self.hp, k };
}

/* Arguments that are not in registers. */
#define MAX_ARGS 1024
static LOCAL val more_args[MAX_ARGS];
val *pml_arg(size_t i) { return more_args + i; }

val pml_restored(void) { return self.restored; }

int pml_is_done(val v) { return is_done(v); }
val pml_result(val v) { return result(v); }
void pml_start_lazy(val v) { start_lazy(v); }
void pml_set_lazy(val v, val r) {
#ifdef PARALLEL
  if (events) end_task((word)F(v)[0]);
#endif
  set_lazy(v, r);
}
val pml_global(val v) { return global(v); }
val pml_last(val v) { return IS_ATOMIC(v) || !v ? v : resolve(v); }
void pml_write(val u, long i, val r) { write_field(u, i, r); }
void pml_print(const char *s) { fputs(s, stdout); }

static NOINLINE _Noreturn void restore_stack(cont *k) {
  self.run->base = k->base;
  forget_frames(self.run);
  memcpy(k->top, k->data, k->base - k->top);
  longjmp(k->regs, 1);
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

#define STACK ((size_t)16 << 30)

static void *reserve(size_t n) {
  void *p = mmap(0, n, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) pml_abort("cannot reserve memory");
  return p;
}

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
__asm__(".text\n.globl pml_switch\npml_switch:\n"
        "push %rbp\npush %rbx\npush %r12\npush %r13\npush %r14\npush %r15\n"
        "mov %rsp, (%rdi)\nmov %rsi, %rsp\n"
        "pop %r15\npop %r14\npop %r13\npop %r12\npop %rbx\npop %rbp\nret\n");
#else
#define SAVED 20
#define RETURN 1
__asm__(".text\n.globl pml_switch\npml_switch:\n"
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

/* Choose what the thread does when a fiber waits, or has finished its task. It returns
   when this fiber has its result, or a new task in [self.stolen]. */
static void schedule(void) {
  fiber *f = self.run, *g;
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
    /* before the search: see [spawn] */
    self.sleeping = 1;
    __atomic_add_fetch(&world.hungry, 1, __ATOMIC_SEQ_CST);
    if (self.waiting < gc.max_waiting && (self.stolen = find_task())) {
      world.started++;
      g = f->runner ? free_fiber() : f;
      break;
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

/* {5 Arrays} */

typedef struct { val p; word n; } mixed;     /* value, or mark and integer */
#define MARK_OF(r) ((val)(-2 * (long)(r) - 1))

static inline word header(val v) {
  word w = LOAD(&W(v));
  return w & 1 ? w : LOAD(&W(w));
}

/* The big arrays are allocated in the major heap: they are never copied, and the minor
   heaps keep the size of a cache. */
#define BIG 4096
word pml_minor_size(word size) { return size < BIG ? size + 1 : 0; }

/* A block for an array of [size] words, in the memory [hp] if there is one and it is small.
   A major GC may be needed: it will start at the next allocation. */
static val array_block(val *hp, word size, word header) {
  if (hp && size < BIG) {
    hp[0] = (val)header;
    return hp + 1;
  }
  val t = major_alloc(size);
  __atomic_add_fetch(&major.used, size + 1, __ATOMIC_RELAXED);
  if (need_major()) __atomic_store_n(&self.limit, 0, __ATOMIC_RELAXED);
  __atomic_store_n(&W(t), header | major.color, __ATOMIC_RELEASE);
  return t;
}

/* Number of words for [n] elements, with a small number of bits. */
word pml_array_size(word n, long bits, long start) {
  if (n >> 32) pml_abort("array too big");
  return start + (n * bits + 63) / 64;
}

/* Build an array where there is enough memory. The values are not initialised after a
   GC, so they must be. */
val pml_new_array(val *hp, word size, word flags, word n, word first) {
  val *t = (val *)array_block(hp, size, size << 20 | flags | ARRAY | 1);
  t[0] = (val)n;
  if (START(flags) == 2) t[1] = (val)first;
  if (HAS_VALUES(flags)) memset(t + START(flags), 0, (size - START(flags)) * sizeof(val));
  return t;
}

static inline word read_raw(char *d, word i, long r) {
  switch (r) {
  case 1: return ((uint8_t *)d)[i];
  case 2: return (long)((int8_t *)d)[i];
  case 3: return ((uint16_t *)d)[i];
  case 4: return (long)((int16_t *)d)[i];
  case 5: return ((uint32_t *)d)[i];
  case 6: return (long)((int32_t *)d)[i];
  default: return ((word *)d)[i];
  }
}

static inline void write_raw(char *d, word i, long bits, word n) {
  switch (bits) {
  case 8: ((uint8_t *)d)[i] = n; break;
  case 16: ((uint16_t *)d)[i] = n; break;
  case 32: ((uint32_t *)d)[i] = n; break;
  case 64: ((word *)d)[i] = n; break;
  default: {                               /* 1, 2 or 4 bits */
    long s = (i * bits) & 7, m = ((1 << bits) - 1) << s;
    uint8_t *b = (uint8_t *)d + (i * bits >> 3);
    *b = (*b & ~m) | (n << s & m);
  }
  }
}

/* Representation of an element, from its mark. */
long pml_repr(val p) { return (long)p < 0 ? (-1 - (long)p) >> 1 : 0; }

/* The type of the indexes, in the header or as a mark. */
long pml_index(val t) { return INDEX(header(t)); }
val pml_index_mark(val t) { return MARK_OF(INDEX(header(t))); }

/* The element number [i], for an array whose representation is not known. */
mixed pml_get(val t, word i) {
  word w = header(t);
  long r = REPR(w);
  val *d = F(t) + START(w);
  if (r == 0) return (mixed){ LOAD(d + i), 0 };
  if (r != BOXED) return (mixed){ MARK_OF(r), read_raw((char *)d, i, r) };
  val v = LOAD(d + i);
  if (IS_ATOMIC(v) || !v || !(header(v) & NUMBER)) return (mixed){ v, 0 };
  return (mixed){ MARK_OF(7), ((word *)v)[0] };
}

/* Write a value in an array being built, that may be in the major heap. */
void pml_put_value(val t, word i, val v) { write_field(resolve(t), i, v); }

void pml_put_raw(val t, word start, word i, long bits, word n) {
  write_raw((char *)(F(t) + start), i, bits, n);
}

/* The array must accept this element: see [pml_fit]. */
void pml_put(val t, word i, val p, word n) {
  word w = header(t);
  long r = REPR(w);
  if (r == 0 || r == BOXED) write_field(resolve(t), START(w) + i, p);
  else write_raw((char *)(F(t) + START(w)), i, REPR_BITS(r), n);
}

/* All the elements of a new array are the same. */
void pml_fill(val t, word start, word nb, long bits, word n) {
  char *d = (char *)(F(t) + start);
  if (!in_minor(t) && HAS_VALUES(W(t)))
    for (word i = 0; i < nb; i++) write_field(t, start + i, (val)n);
  else if (bits == 8) memset(d, n, nb);
  else if (bits < 8) {
    long b = 0;
    for (long i = 0; i < 8; i += bits) b |= n << i;
    memset(d, b, (nb * bits + 7) / 8);
  } else for (word i = 0; i < nb; i++) write_raw(d, i, bits, n);
}

word pml_copy_size(val t) { return WSIZE(header(t)); }

val pml_copy(val *hp, val t) {
  word w = header(t);
  val u = array_block(hp, WSIZE(w), w & ~(word)(MARK | COLOR));
  if (in_minor(u) || !HAS_VALUES(w)) memcpy(u, t, WSIZE(w) * sizeof(val));
  else {
    memcpy(u, t, START(w) * sizeof(val));
    memset(F(u) + START(w), 0, (WSIZE(w) - START(w)) * sizeof(val));
    for (word i = START(w); i < WSIZE(w); i++) write_field(u, i, LOAD(F(t) + i));
  }
  return u;
}

/* The first index of an array. */
static inline word first_index(val t) { return START(W(t)) == 2 ? ((word *)t)[1] : 0; }

/* Copy the elements of [t] between two indexes in the array [u]. */
static void copy_part(val u, val t, word lo, word hi, long bits) {
  char *d = (char *)(F(u) + START(W(u))), *s = (char *)(F(t) + START(W(t)));
  word i = lo - first_index(u), j = lo - first_index(t), n = hi - lo + 1;
  if (HAS_VALUES(W(t)))
    for (word k = 0; k < n; k++)
      write_field(u, START(W(u)) + i + k, LOAD(F(t) + START(W(t)) + j + k));
  else if (bits >= 8) memcpy(d + i * bits / 8, s + j * bits / 8, n * bits / 8);
  else for (word k = 0; k < n; k++) {
    word a = (i + k) * bits, b = (j + k) * bits, m = (1 << bits) - 1;
    word e = (((uint8_t *)s)[b / 8] >> b % 8) & m;
    uint8_t *p = (uint8_t *)d + a / 8;
    *p = (*p & ~(m << a % 8)) | e << a % 8;
  }
}

static val new_part(val t, word lo, word hi, long bits, long start) {
  word n = hi - lo + 1;
  return pml_new_array(0, pml_array_size(n, bits, start), W(t) & 0xfff00, n, lo);
}

/* The array with the elements of the part [t], which has these bounds. There is no copy if
   [t] is a whole array. */
val pml_whole(val t, word lo, word hi, long bits, long start) {
  word n = hi - lo + 1;
  if (((word *)t)[0] == n && (!n || first_index(t) == lo)) return t;
  val u = new_part(t, lo, hi, bits, start);
  copy_part(u, t, lo, hi, bits);
  return u;
}

/* The part from [lo] to [hi], with the elements of [t] before [m] and then the ones of [u].
   There is no copy if they are two parts of the same array. */
val pml_join(val t, val u, word lo, word m, word hi, long bits, long start) {
  if (t == u) return t;
  val r = new_part(t, lo, hi, bits, start);
  copy_part(r, t, lo, m - 1, bits);
  copy_part(r, u, m, hi, bits);
  return r;
}

/* Memory to put the element [p] in the array [t]. An array usually has the same
   representation as its new elements. Otherwise its integers must be in blocks. */
word pml_fit_size(val t, val p) {
  word w = header(t);
  long r = REPR(w), q = pml_repr(p);
  if (LIKELY(r == q)) return 0;
  word n = ((word *)t)[0];
  word box = q ? 2 : 0;
  if (r == BOXED) return box;
  return box + 1 + START(w) + n + (r ? 2 * n : 0);
}

static val box(val **hp, word n) {
  val *p = *hp;
  p[0] = (val)((word)1 << 18 | NUMBER | 1);
  p[1] = (val)n;
  *hp = p + 2;
  return p + 1;
}

/* The results are in [self]. */
void pml_fit(val *hp, val t, val p, word n) {
  t = resolve(t);             /* a GC may have copied it */
  word w = header(t);
  long r = REPR(w);
  if ((long)p < 0) p = box(&hp, n);
  if (r != BOXED) {
    word nb = ((word *)t)[0], start = START(w);
    val *d = F(t) + start;
    val *u = hp + 1;
    hp += 1 + start + nb;
    u[-1] = (val)((start + nb) << 20 | INDEX(w) << 16 | (word)BOXED << 12 | (w & 512) | 256 | ARRAY
                  | 1);
    memcpy(u, t, start * sizeof(val));
    for (word i = 0; i < nb; i++)
      u[start + i] = r ? box(&hp, read_raw((char *)d, i, r)) : LOAD(d + i);
    t = u;
  }
  self.array = t;
  self.element = p;
}
val pml_fit_array(void) { return self.array; }
val pml_fit_element(void) { return self.element; }

void pml_main(char *hp);
int main(int argc, char **argv) {
  pml_init(argv);
  pml_add_static(&the_clock);
  pml_main(self.hp);
  exit(0);
}
