/* Runtime of the programs compiled by PML. */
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

/* With LLVM defined, this file is linked with a program compiled by LLVM: the values are
   in the C stack, and there is no shadow stack. */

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
#define COLOR 4               /* see [major.color] */
#define KIND(w) ((w) & 56)
#define VALUES 0              /* all the fields are values */
#define SKIP 8                /* the first field is not a value */
#define CONT 16               /* continuation */
#define STATIC 24             /* constant closure */
#define LAZY 32               /* code, state, result, and values used by the code */
#define WORD(size, kind) ((val)((word)(size) << 6 | (kind) | 1))
#define WSIZE(w) ((w) >> 6)
#define W(v) (((word *)(v))[-1])

/* The last word of a frame of the shadow stack: its size and its age. */
#define FRAME(n) ((val)(word)((n) << 2))
#define AGE(f) ((word)(f) & 3)
#define FRAME_SIZE(f) ((word)(f) >> 2)

/* tests/gc/stress.c includes this file, and changes these definitions. */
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
/* The allocation pointer is in a register that the C functions preserve. [self.hp] is
   only up to date in the GC, and when the thread is stopped. */
#if defined(__GNUC__) && !defined(__clang__) && defined(__x86_64__)
register char *alloc_ptr asm("r15");
#define HP alloc_ptr
#elif defined(__GNUC__) && !defined(__clang__) && defined(__aarch64__)
register char *alloc_ptr asm("x28");
#define HP alloc_ptr
#else
#define HP self.hp
#endif
#define SAVE_HP() ((void)(self.hp = HP))
#define LOAD_HP() ((void)(HP = self.hp))

#define NOINLINE __attribute__((noinline))
#define UNUSED __attribute__((unused))
#define LIKELY(b) __builtin_expect(!!(b), 1)

NOINLINE UNUSED _Noreturn void pml_abort(const char *msg) {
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

#define CLASSES 34            /* sizes of the small blocks of the major heap */

/* Frame of a function compiled by LLVM, where it calls the next one: return address of
   this call, stack pointer and frame pointer. */
typedef struct { word pc; char *sp, *fp; } frame;

/* State of a thread. */
typedef struct {
  char *hp, *limit;           /* allocation in the active heap */
  char *start;                /* of the active heap */
  size_t size;                /* of the active heap, in bytes */
  int id;
  int active, static_;        /* its minor heaps, or -1 */
  word horizon;               /* see [heaps] */
  unsigned phase;             /* odd when it copies blocks */
  val *stack, *top;           /* shadow stack, [top] is only known when it stops */
  char *base;                 /* bottom of the C stack for [save] */
  val *shadow_base;           /* the same for the shadow stack */
  val restored;
#ifdef LLVM
  val root;                   /* another value that the GC must visit */
  frame last_frame;           /* the last one, when it stops */
  /* see [visit_stack] */
  char *seen_sp, *old_sp;
  word real;
  char *seen_fp;
  int stride;
#endif
  word *free[CLASSES];        /* free blocks of the major heap */
  stack todo;                 /* blocks to visit */
  stack grey;                 /* lazy values of the major heap with a young result */
  stack results;              /* their new results */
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
} thread;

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
} gc;

/* Events, written in the file PML_TRACE at the end: see bench/parallel.py. */
#define EVENTS (1 << 22)
static struct event { double time; int id; char kind; } *events;
static long nb_events;

static double now(void);
static void trace(int id, char kind) {
  if (LIKELY(!events)) return;
  long i = __atomic_fetch_add(&nb_events, 1, __ATOMIC_RELAXED);
  if (i < EVENTS) events[i] = (struct event){ now(), id, kind };
}

static void write_trace(void) {
  FILE *f = fopen(getenv("PML_TRACE"), "w");
  trace(0, 't');
  if (!f) return;
  for (long i = 0; i < nb_events && i < EVENTS; i++)
    fprintf(f, "%.7f %d %c\n", events[i].time, events[i].id, events[i].kind);
  fclose(f);
}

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
  int stopping;               /* a thread collects all the heaps, or waits for it */
  int hungry;                 /* a new task can be started now */
  int copying;                /* number of threads that copy blocks (atomic) */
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

/* The C stack and the shadow stack are copied between [save] and the enclosing
   [delim], and copied back at the same address by [restore]. */
typedef struct {
  jmp_buf regs;
  char *top, *base;
  val *shadow_top, *shadow_base;
  size_t size, shadow_size;
#ifdef LLVM
  frame last_frame;
#endif
  char data[];
} cont;

static inline val *cont_shadow(cont *k) { return (val *)(k->data + k->size); }

/* {5 Lazy values} */

/* State of a lazy block. It is computed by the thread [id], and another thread may
   wait for the result. */
#define DONE ATOM(1)
#define RUNNING(id) ATOM(2 + 2 * (id))
#define WAITED(s) ((val)((word)(s) | 2))
#define IS_WAITED(s) ((s) == WAITED(s) && (s) != DONE)
#define STATE(v) LOAD(F(v) + 1)

/* The thread that owns a block may have copied it. All the threads must change the
   same lazy value: a change is done in the block, and then in its copy if there is
   one. The thread that copies does the converse. */
static inline val resolve(val v) {
  word w = LOAD(&W(v));
  return w & 1 ? v : (val)w;
}

static void notify(void) {
  lock();
  pthread_cond_broadcast(&world.done);
  unlock();
}

/* The lazy value [v] may have changed while it was copied in [c]. */
static void transfer(val v, val c) {
  val s = STATE(v), old = STATE(c);
  for (;;) {
    val new;
    if (old == DONE && IS_WAITED(s)) notify();
    if (old == DONE || old == s || !s) return;
    if (s == DONE) {
      SET(F(c) + 2, LOAD(F(v) + 2));
      new = DONE;
    } else if (!old) new = s;
    else if (IS_WAITED(s) && !IS_WAITED(old)) new = WAITED(old);
    else return;
    if (CAS(F(c) + 1, &old, new)) {
      if (new == DONE && IS_WAITED(old)) notify();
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

#ifndef LLVM
/* Visit the frames between two addresses. The age of a frame is the number of
   collections that have visited it. A value is in the major heap after [gc.nb] ones,
   and the frames below are at least as old: they do not have to be visited. This is
   also true for a continuation, because the stack below it is visited too.
   The roots of the major GC are in all the frames.
   All the frames of the copy of a continuation are visited: another thread may have
   been changing them during the copy. */
static void visit_frames(thread *t, val *bottom, val *top, int copy) {
  while (top > bottom && (copy || gc.snapshot || AGE(top[-1]) < gc.nb)) {
    word n = FRAME_SIZE(top[-1]);
    if (!copy && AGE(top[-1]) < gc.nb) top[-1] = (val)((word)top[-1] + 1);
    top -= n + 1;
    for (word i = 0; i < n; i++) top[i] = visit(t, top[i], copy);
  }
}

static void visit_stack(thread *t) { visit_frames(t, t->stack, t->top, 0); }

static void visit_cont(thread *t, cont *k, int copy) {
  val *bottom = cont_shadow(k);
  visit_frames(t, bottom, bottom + k->shadow_size, copy);
}

static void mark_cont(cont *k) {
  val *bottom = cont_shadow(k), *top = bottom + k->shadow_size;
  while (top > bottom) {
    word n = FRAME_SIZE(top[-1]);
    top -= n + 1;
    for (word i = 0; i < n; i++) mark(top[i]);
  }
}

#else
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

/* The collections of a thread do not visit again the frames that did not run since
   [gc.nb] of them, because their values are in the major heap. The stack pointer of a
   frame is at least [t->seen_sp] if it did not run since the last collection, and
   [t->old_sp] if it did not have to be visited. To know it, the return address to the
   first frame after [t->seen_sp] is replaced by [pml_stub], which moves the limit. The
   real one is in [t->real], or 0. The position of this address may change in a tail
   call. */
#define NOWHERE ((char *)~(word)0)
extern char pml_stub[];

/* Where the return address is replaced. */
static word *stub_slot(thread *t) {
  if (!t->real) return 0;
  frame f = t->last_frame;
  for (;;) {
    site *s = find_site(f.pc);
    if (!s) pml_abort("the limit of the frames is lost");
    if (*RETURN_SLOT(f, s) == (word)pml_stub) return RETURN_SLOT(f, s);
    f = caller(f, s, 0);
  }
}

static void remove_stub(thread *t) {
  word *slot = stub_slot(t);
  if (slot) *slot = t->real;
  t->real = 0;
}

/* All the frames must be visited. */
static void forget_frames(thread *t) {
  remove_stub(t);
  t->seen_sp = t->old_sp = NOWHERE;
}

/* Put the limit at the frame that called the one of [f]. */
static void set_limit(thread *t, frame f, site *s) {
  frame c = caller(f, s, 0);
  if (!find_site(c.pc)) { t->seen_sp = t->old_sp = NOWHERE; return; }
  t->real = c.pc;
  *RETURN_SLOT(f, s) = (word)pml_stub;
  t->seen_sp = c.sp;
  t->seen_fp = c.fp;
  if (t->old_sp < t->seen_sp) t->old_sp = t->seen_sp;
}

/* The program returns to the frame of the limit. The result is its address. */
__attribute__((used)) word pml_move_limit(void) {
  word pc = self.real;
  frame f = { pc, self.seen_sp, self.seen_fp };
  self.real = 0;
  for (int i = 0; i < self.stride; i++) {
    frame c = caller(f, find_site(f.pc), 0);
    if (!find_site(c.pc)) break;
    f = c;
  }
  if (self.stride < 256) self.stride = 2 * self.stride + 1;
  set_limit(&self, f, find_site(f.pc));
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

static void visit_stack(thread *t) {
  frame f = t->last_frame;
  site *s, *last = find_site(f.pc);
  char *end = gc.snapshot ? NOWHERE : t->old_sp;
  t->root = visit(t, t->root, 0);
  if (!last) return;
  remove_stub(t);
  while (f.sp < end && (s = find_site(f.pc))) {
    VALUES_OF(s, f.sp, x, *x = visit(t, *x, 0));
    f = caller(f, s, 0);
  }
  t->old_sp = gc.nb == 2 ? t->seen_sp : 0;
  t->stride = 0;
  set_limit(t, t->last_frame, last);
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
#endif

/* Visit what the blocks contain. */
static void visit_blocks(thread *t, int deep) {
  while (self.todo.nb) {
    val v = (val)self.todo.data[--self.todo.nb];
    word w = LOAD(&W(v));
    if (!(w & 1)) w = LOAD(&W(w)); /* another thread has copied it */
    size_t n = WSIZE(w);
    int minor = in_minor(v);
    self.seen += n + 1;
    if (KIND(w) == CONT) {
      visit_cont(t, v, !minor);
      continue;
    }
    for (size_t i = KIND(w) != VALUES; i < n; i++) {
      int result = KIND(w) == LAZY && i == 2;
      val x = LOAD(F(v) + i);
      val y = visit(t, x, deep || !(minor || result));
      if (x != y) SET(F(v) + i, y);
      if (result && !minor && !IS_ATOMIC(y) && y && in_minor(y))
        push(&t->grey, (word)v);
    }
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
      else
        for (size_t i = KIND(w) != VALUES; i < WSIZE(w); i++) mark(LOAD(F(v) + i));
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
   is copied too. A thread never waits when it copies. The copies seen by a private
   collection are finished, because the threads that made them have no horizon. */
static void wait_copies(void) {
  if (self.alone) return;
  FENCE();
  if (!LOAD(&world.copying)) return;
  THREADS(t) {
    if (t == &self) continue;
    unsigned p = LOAD(&t->phase);
    while ((p & 1) && LOAD(&t->phase) == p) sched_yield();
  }
}

static void start_copies(void) {
  if (world.nb == 1) return;
  __atomic_add_fetch(&world.copying, 1, __ATOMIC_SEQ_CST);
  __atomic_add_fetch(&self.phase, 1, __ATOMIC_SEQ_CST);
}
static void end_copies(void) {
  if (world.nb == 1) return;
  __atomic_add_fetch(&self.phase, 1, __ATOMIC_SEQ_CST);
  __atomic_sub_fetch(&world.copying, 1, __ATOMIC_SEQ_CST);
  wait_copies();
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
  visit_stack(t);
  t->restored = visit(t, t->restored, 0);
  for (long i = 0; i < nb_tasks; i++) tasks[i] = visit(t, tasks[i], 0);
  if (world.nb == 1)
    for (size_t i = 0; i < gc.statics.nb; i += 2) {
      val *p = (val *)gc.statics.data[i];
      for (size_t j = 0; j < gc.statics.data[i + 1]; j++) p[j] = visit(t, p[j], 0);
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
  if (t->private && world.hungry && t->first < t->last) {
    world.hungry = 0;         /* a worker could not take these tasks */
    pthread_cond_signal(&world.work);
  }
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
static void stop(val *top) {
  self.top = top;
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
  stop(self.top);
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
static void wait_major(val *top) {
  if (LOAD(&major.phase) == IDLE
      || LOAD(&major.used) < 2 * major.last + (16 << 20)) return;
  double start = now();
  pthread_mutex_lock(&world.mutex);
  stop(top);
  while (LOAD(&major.phase) != IDLE) pthread_cond_wait(&world.resume, &world.mutex);
  restart();
  gc.wait_time += now() - start;
  pthread_mutex_unlock(&world.mutex);
}

/* The heap is full, or another thread asks for a GC by changing [limit]: free at
   least [need] bytes. */
static NOINLINE void pml_gc(val *top, size_t need) {
  self.top = top;
  SAVE_HP();
  wait_major(top);
  if (world.nb == 1) {
    double start = now();
    int is_major = need_major();
    if (is_major) start_snapshot();
    collect(&self, need);
    if (is_major) end_snapshot();
    if (now() - start > gc.max_pause) gc.max_pause = now() - start;
    LOAD_HP();
    return;
  }
  lock();
  do {
    if (world.stopping) {
      stop(top);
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
  LOAD_HP();
}

/* Allocation of [n] words, for one or several blocks. */
#define FULL(n) \
  __builtin_expect(HP + (n) * sizeof(val)                                      \
                   > __atomic_load_n(&self.limit, __ATOMIC_RELAXED), 0)

static inline UNUSED val alloc(size_t size, int kind) {
  val *p = (val *)HP;
  HP += (size + 1) * sizeof(val);
  p[0] = WORD(size, kind);
  return p + 1;
}

/* The values used by a lazy block are not kept alive any more. Only the size in [W]
   changes. */
static inline void forget(val v) {
  word w = LOAD(&W(v));
  if (!(w & 1) || KIND(w) != LAZY || WSIZE(w) <= 3) return;
  int minor = in_minor(v);
  if (!minor) for (size_t i = 3; i < WSIZE(w); i++) shade(F(v)[i]);
  while ((w & 1) && WSIZE(w) > 3) {
    word new = (w & 63) | 3 << 6;
    if (world.nb == 1 && minor) { W(v) = new; return; }
    if (CAS(&W(v), &w, new)) return;
  }
}

/* The values used by the block have been read. */
static UNUSED inline void start_lazy(val v) { forget(resolve(v)); }

static UNUSED inline int is_done(val v) {
#ifdef PARALLEL
  if (STATE(v) != DONE) v = resolve(v);
#endif
  return STATE(v) == DONE;
}

/* Read a result which is in a minor heap of another thread. This heap is not used
   again before the lazy value is updated: if the result is still the same after
   [hold], the heap contains it. */
static NOINLINE val foreign_result(val v) {
  for (;;) {
    val r = LOAD(F(v) + 2);
    if (IS_ATOMIC(r) || !r) return r;
    if (!foreign(r)) { wait_copies(); return r; }
    int i = heap_of(r);
    if (self.horizon == NEVER || self.horizon > LOAD(&heaps.horizon[i])) {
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
static UNUSED inline val result(val v) {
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
static UNUSED void set_lazy(val v, val r) {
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
    if (IS_WAITED(s)) notify();
    forget(u);                /* again: it may have been copied during [start_lazy] */
    FENCE();
    if (resolve(v) == u) return;
  }
}

/* The global variables are only written once, and any thread can read them. */
static UNUSED val global(val v) {
  return world.nb > 1 && !IS_ATOMIC(v) && v ? promote(v) : v;
}

#ifndef LLVM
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

/* The frame of this function is below the one of [save], which is copied entirely. */
static NOINLINE UNUSED cont *new_cont(val *env, val *shadow_top) {
  char *top = __builtin_frame_address(0);
  size_t n = (self.base - top + sizeof(val) - 1) & ~(sizeof(val) - 1);
  size_t m = shadow_top - self.shadow_base;
  size_t size = (sizeof(cont) + n) / sizeof(val) + 1 + m;
  if (FULL(size + 1)) {
    shadow_top[0] = *env;
    shadow_top[1] = FRAME(1);
    pml_gc(shadow_top + 2, (size + 1) * sizeof(val));
    *env = shadow_top[0];
  }
  cont *k = alloc(size, CONT);
  k->top = top;
  k->base = self.base;
  k->size = n;
  k->shadow_top = shadow_top;
  k->shadow_base = self.shadow_base;
  k->shadow_size = m;
  memcpy(cont_shadow(k), self.shadow_base, m * sizeof(val));
  return k;
}

static NOINLINE UNUSED val save(fun f, val env, val *top) {
  __builtin_unwind_init();
  cont *k = new_cont(&env, top);
  if (setjmp(k->regs)) {
    LOAD_HP();                /* [longjmp] has restored an old value */
    return self.restored;
  }
  memcpy(k->data, k->top, k->base - k->top);
  return f(k, env, top);
}

#else
/* The functions that the program calls. The ones that may do a GC have the allocation
   pointer as first argument, and as first result. */
typedef struct { char *hp; val v; } result_hp;

#define ENTER(hp_)                                                                  \
  (self.hp = (hp_),                                                                 \
   self.last_frame = (frame){ (word)__builtin_return_address(0), CALLER_SP(),       \
                              *(char **)__builtin_frame_address(0) })

NOINLINE __attribute__((cold)) char *pml_collect(char *hp, size_t need) {
  ENTER(hp);
  pml_gc(0, need);
  return self.hp;
}

int pml_full(char *hp, size_t n) {
  return __builtin_expect(hp + n > __atomic_load_n(&self.limit, __ATOMIC_RELAXED), 0);
}

char *pml_enter(char *base) {
  char *old = self.base;
  self.base = base;
  return old;
}
void pml_leave(char *old) { self.base = old; }
void pml_set_root(val v) { self.root = v; }
val pml_get_root(void) {
  val v = self.root;
  self.root = UNIT;
  return v;
}

/* The frame of this function is below the one of [pml_capture], which is copied
   entirely. */
static NOINLINE cont *new_cont(void) {
  char *top = __builtin_frame_address(0);
  size_t n = (self.base - top + sizeof(val) - 1) & ~(sizeof(val) - 1);
  size_t size = (sizeof(cont) + n) / sizeof(val) + 1;
  if (FULL(size + 1)) pml_gc(0, (size + 1) * sizeof(val));
  cont *k = alloc(size, CONT);
  k->top = top;
  k->base = self.base;
  k->size = n;
  k->last_frame = self.last_frame;
  return k;
}

NOINLINE result_hp pml_capture(char *hp) {
  __builtin_unwind_init();
  ENTER(hp);
  cont *k = new_cont();
  if (setjmp(k->regs)) return (result_hp){ self.hp, UNIT };
  memcpy(k->data, k->top, k->base - k->top);
  char *slot = (char *)stub_slot(&self);
  if (slot && slot < k->base)
    *(word *)(k->data + (slot - k->top)) = self.real;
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
void pml_set_lazy(val v, val r) { set_lazy(v, r); }
val pml_global(val v) { return global(v); }
void pml_print(const char *s) { fputs(s, stdout); }
#endif

static NOINLINE UNUSED _Noreturn void restore_stack(cont *k) {
  self.base = k->base;
#ifdef LLVM
  forget_frames(&self);
#else
  self.shadow_base = k->shadow_base;
  memcpy(k->shadow_base, cont_shadow(k), k->shadow_size * sizeof(val));
#endif
  memcpy(k->top, k->data, k->base - k->top);
  SAVE_HP();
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

/* Only one thread computes a lazy value. */
static UNUSED inline int take_task(val v) {
  if (world.nb == 1) return 1;
  val u;
  int mine = 0;
  do {
    val old = UNIT;
    u = resolve(v);
    if (!CAS(F(u) + 1, &old, RUNNING(self.id))
        && !(mine && WAITED(old) == WAITED(RUNNING(self.id)))) return 0;
    mine = 1;
    FENCE();
  } while (resolve(v) != u);
  self.stolen = UNIT;
  long n = self.last - 1;
  if (self.tasks[n & (TASKS - 1)] == v && n >= LOAD(&self.first)) SET(&self.last, n);
  return 1;
}

/* The oldest task of a thread. Called with the mutex. During a private collection, only
   the tasks of the major heap can be taken. */
static val steal(void) {
  THREADS(t)
    while (t->first < __atomic_load_n(&t->last, __ATOMIC_SEQ_CST)) {
      val v = t->tasks[t->first & (TASKS - 1)];
      if (v && foreign(v) && !hold(heap_of(v))) break;
      SET(&t->first, t->first + 1);
      if (v && STATE(resolve(v)) == UNIT) return v;
    }
  return UNIT;
}

/* Wait for the result of a task taken by another thread. A worker can take the place
   of this thread in the meantime. */
static NOINLINE UNUSED val wait_task(val v, val *top) {
  if (v == self.stolen) { self.stolen = UNIT; return UNIT; }
  for (int i = 0; i < 1000; i++) if (is_done(v)) return result(v);
  lock();
#ifdef LLVM
  val *root = &self.root;
#else
  val *root = top;
  top[1] = FRAME(1);
  top += 2;
#endif
  *root = v;
  SAVE_HP();
  stop(top);
  trace(self.id, 't');
  world.active--;
  set_hungry();
  if (world.hungry) pthread_cond_signal(&world.work);
  for (;;) {
    val u = resolve(LOAD(root)), s = STATE(u);
    if (s == DONE) break;
    if (!s) {                 /* its new state is not known yet */
      unlock();
      sched_yield();
      lock();
      continue;
    }
    if (WAITED(s) == WAITED(RUNNING(self.id)))
      pml_abort("a lazy value needs its own result");
    if (!IS_WAITED(s) && !CAS(F(u) + 1, &s, WAITED(s))) continue;
    FENCE();
    if (resolve(LOAD(root)) == u) pthread_cond_wait(&world.done, &world.mutex);
  }
  restart();
  LOAD_HP();
  world.active++;
  trace(self.id, 'T');
  set_hungry();
  unlock();
  return result(*root);
}

#ifdef LLVM
NOINLINE result_hp pml_wait(char *hp) {
  ENTER(hp);
  val v = wait_task(self.root, 0);
  self.root = UNIT;
  return (result_hp){ self.hp, v };
}
void pml_spawn(val v) { spawn(v); }
int pml_take_task(val v) { return take_task(v); }

char *pml_run(char *hp, val code, val env);
#endif

/* The first heaps of a thread. */
static void init_thread(int id, int threads) {
  self.id = id;
#ifdef LLVM
  self.seen_sp = self.old_sp = NOWHERE;
#endif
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

static UNUSED void *worker(void *arg) {
  int id = (int)(intptr_t)arg;
  self.stack = self.shadow_base = reserve(STACK);
  self.tasks = calloc(TASKS, sizeof(val));
  pthread_mutex_lock(&world.mutex);
  init_thread(id, 0);
  world.idle++;
  stop(self.stack);
  pthread_cond_signal(&world.all_stopped);
  for (;;) {
    val v;
    for (;;) {
      if (world.stopping || self.busy) pthread_cond_wait(&world.resume, &world.mutex);
      else {
        set_hungry();
        if (world.hungry && (v = steal())) break;
        pthread_cond_wait(&world.work, &world.mutex);
      }
    }
    self.stopped = 0;
    LOAD_HP();
    world.stopped--;
    world.idle--;
    world.active++;
    world.started++;
    set_hungry();
    if (world.hungry) pthread_cond_signal(&world.work);
    self.stolen = v;
    pthread_mutex_unlock(&world.mutex);
    trace(id, 'T');
#ifdef LLVM
    self.hp = pml_run(self.hp, F(v)[0], v);
    self.last_frame.pc = 0;
#else
    ((fun)F(v)[0])(UNIT, v, self.stack);
#endif
    trace(id, 't');
    self.stolen = UNIT;
    pthread_mutex_lock(&world.mutex);
    SAVE_HP();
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
  set_hungry();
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
    fprintf(stderr, "processors: %d, tasks started by workers: %ld, "
            "GC of all the threads: %ld\n",
            world.max_active, world.started, gc.stops);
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
  gc.first_size = option("size", 256) << 10;
  gc.stress = option("stress", 0);
  gc.sync = option("sync", 0);
  gc.dynamic = option("dynamic", 1);
  gc.threshold = option("threshold", 30) * 1e-3;
  gc.min = option("min", 256) << 10;
  gc.max = option("max", 8 << 10) << 10;
  int threads = 1;
#ifdef PARALLEL
  const char *workers = getenv("PML_WORKERS");
  world.max_active = workers ? atoi(workers) : (int)sysconf(_SC_NPROCESSORS_ONLN);
  if (world.max_active < 1) world.max_active = 1;
  if (world.max_active > MAX_THREADS / 2) world.max_active = MAX_THREADS / 2;
  if (world.max_active > 1) threads = 4 * world.max_active;
  if (threads > MAX_THREADS) threads = MAX_THREADS;
#endif
#ifdef LLVM
  init_sites();
#endif
  heaps.total = threads * SLOTS * REGION;
  heaps.base = reserve(heaps.total);
  self.stack = self.shadow_base = reserve(STACK + PAGE);
  mprotect((char *)self.stack + STACK, PAGE, PROT_NONE);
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
  LOAD_HP();
  return self.stack;
}

#ifdef LLVM
NOINLINE void pml_restore(char *hp, val k, val v) {
  ENTER(hp);
  restore(k, v);
}
void pml_add_static(val *p) { add_static(p, sizeof(val)); }

void pml_main(char *hp);
int main(int argc, char **argv) {
  pml_init(argv);
  pml_main(self.hp);
  exit(0);
}
#endif
