/* Values are pointers to blocks, or odd integers for constructors without
   argument. Dead values and the empty record are UNIT. See GC.md. */
typedef void *val;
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
/* The address of the copy, when the block has moved. A flag says that the thread that made it is not the
   one of the heap. */
#define NEW(w) ((val)((w) & ~(word)7))
#define BY_OTHER 2

/* {5 Arrays} */

/* An array contains the number of elements, possibly the first index (otherwise this is
   0), and the elements. After the first byte, its header has two flags, 4 bits for the
   representation of the elements, 4 for the one of the indexes, and the number of words. */
#define HAS_VALUES(w) ((w) >> 8 & 1)
#define START(w) (1 + ((w) >> 9 & 1))       /* position of the first element */
#define REPR(w) ((w) >> 12 & 15)            /* 0: values, 1 to 8: type of the integers */
#define INDEX(w) ((w) >> 16 & 15)           /* 1 to 8: type of the indexes */
#define BOXED 15                            /* values, or blocks with an integer */
#define REPR_BITS(r) ((r) == 0 || (r) == BOXED ? 64 : (int64_t)8 << (((r) - 1) >> 1))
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

NOINLINE _Noreturn API void pml_abort(const char *msg) {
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
  int64_t first, last;           /* only the thread itself changes [last] */
  val stolen;                 /* task that this thread tries to take */
  int stopped;                /* it waits: another thread can do its GC */
  int busy;                   /* another thread is doing its GC */
  int private;                /* its GC is running, and only visits its own blocks:
                                 no other thread can start to use them */
  int alone;                  /* no other thread visits the same blocks */
  int must_wait;              /* it may have seen a copy of another thread */
  int collecting;             /* it collects the heaps of all the threads */
  /* see [choose_mode] */
  int keep;                   /* the blocks of the active heap are not promoted */
  size_t kept;                /* words of these blocks in the last collection */
  int direct;                 /* the next collection will promote everything */
  long minors;
  double wait_start, wait_end; /* before and after its copies, because of the other threads */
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
  double max_pause, wait_time, stop_time;
  int64_t max_waiting;           /* greatest number of fibers that wait in a thread. Another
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
  int64_t i = __atomic_fetch_add(&nb_events, 1, __ATOMIC_RELAXED);
  if (i < EVENTS) events[i] = (struct event){ now(), id, kind, code };
}
static void trace(int id, char kind) { trace_code(id, kind, 0); }

static void write_trace(void) {
  FILE *f = fopen(getenv("PML_TRACE"), "w");
  trace(0, 't');
  if (!f) return;
  for (int64_t i = 0; i < nb_events && i < EVENTS; i++)
    if (events[i].kind == 'C')
      fprintf(f, "%.7f %d C %llx\n", events[i].time, events[i].id, (long long)events[i].code);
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
