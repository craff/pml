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

/* The smallest horizon of the heaps that are not retired. */
static word oldest(void) {
  word h = NEVER;
  THREADS(t) {
    if (t->horizon < h) h = t->horizon;
    if (t->static_ >= 0 && heaps.horizon[t->static_] < h) h = heaps.horizon[t->static_];
  }
  return h;
}

/* Free the retired heaps that nobody can read any more. */
static void release(void) {
  word h = oldest();
  /* [h] is the horizon of all that is kept: the last heaps are kept first */
  stack *s = &heaps.retired;
  size_t n = s->nb;
  while (n && heaps.date[s->data[n - 1]] >= h) {
    n--;
    if (heaps.horizon[s->data[n]] < h) h = heaps.horizon[s->data[n]];
  }
  for (size_t i = 0; i < n; i++) {
    heaps.state[s->data[i]] = FREE;
    if (GC_TEST || gc.stress) {
      size_t size = GC_TEST ? gc.max : gc.min;
      commit(heaps.base + s->data[i] * REGION, size);
      memset(heaps.base + s->data[i] * REGION, 0xaa, size);
    }
  }
  memmove(s->data, s->data + n, (s->nb - n) * sizeof(word));
  s->nb -= n;
}

static void retire(int i) {
  heaps.state[i] = RETIRED;
  heaps.date[i] = heaps.clock++;
  push(&heaps.retired, i);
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
  heaps.horizon[i] = t->horizon;
  t->start = t->hp = heaps.base + i * REGION;
  commit(t->start, t->size);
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
  for (int64_t i = (PAGE - sizeof(page)) / sizeof(word) / n - 1; i >= 0; i--) {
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

/* The stack is copied from [top] to [base], and copied back at the same address by [restore].
   [delim] is the end of the stack, where [base] usually is. */
typedef struct {
  registers regs;
  char *top, *base, *delim;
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
