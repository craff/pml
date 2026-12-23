/* Runtime of the programs compiled by PML. */
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <alloca.h>
#include <sys/resource.h>

/* Values are pointers to blocks, or odd integers for constructors without
   argument. Dead values and the empty record are UNIT. */
typedef void *val;
#define F(v) ((val *)(v))
#define UNIT ((val)0)
#define ATOM(n) ((val)(intptr_t)(2 * (n) + 1))
#define IS_ATOMIC(v) ((intptr_t)(v) & 1)
#define ATOM_INDEX(v) ((intptr_t)(v) >> 1)


#define NOINLINE __attribute__((noinline))
#define UNUSED __attribute__((unused))

/* Allocation of a block with [n] words, which must all be initialized. */
#ifdef PML_NOGC
#define ALLOC(n) malloc(n)
static inline UNUSED val *alloc(size_t n) { return malloc(n * sizeof(val)); }
#else
#include <gc.h>
#define ALLOC(n) GC_MALLOC(n)
/* Free lists of blocks with an even number of words. */
#define MAX_SMALL 32
static void *free_lists[MAX_SMALL / 2 + 1];
static inline UNUSED val *alloc(size_t n) {
  if (n > MAX_SMALL) return GC_MALLOC(n * sizeof(val));
  size_t i = (n + 1) / 2;
  void *p = free_lists[i];
  if (__builtin_expect(!p, 0)) {
    p = GC_malloc_many(2 * i * sizeof(val));
    if (!p) abort();
  }
  free_lists[i] = GC_NEXT(p);
  return p;
}
#endif

/* If necessary, the first word of a block is a header with the index of the
   constructor and the size of the record. */
#define HEADER(index, size) ((val)(intptr_t)((index) << 16 | (size)))
#define BLOCK_INDEX(v) ((intptr_t)F(v)[0] >> 16)
#define SIZE(v) ((intptr_t)F(v)[0] & 0xffff)
#define FIELD(v, i) F(v)[1 + (i) % SIZE(v)]
#define INDEX(v) (IS_ATOMIC(v) ? ATOM_INDEX(v) : BLOCK_INDEX(v))
#define ARG(v) (IS_ATOMIC(v) ? UNIT : F(v)[1])

static NOINLINE UNUSED _Noreturn void pml_abort(const char *msg) {
  fflush(stdout);
  fprintf(stderr, "pml: %s\n", msg);
  exit(2);
}

/* Continuations: the stack is copied between [save] and the enclosing [delim],
   and copied back at the same address by [restore]. */
typedef struct {
  jmp_buf regs;
  char *top, *base;
  size_t size;
  val arg;
  char data[];
} cont;

static char *base;
static cont *current;

static NOINLINE UNUSED val delim(val (*f)(val, val), val env) {
  char *old = base;
  base = __builtin_frame_address(0);
  val r = f(0, env);
  base = old;
  return r;
}

static NOINLINE UNUSED cont *new_cont(void) {
  char *top = __builtin_frame_address(0);
  size_t n = base - top;
  cont *k = ALLOC(sizeof(cont) + n);
  k->top = top;
  k->base = base;
  k->size = n;
  return k;
}

static NOINLINE UNUSED val save(val (*f)(val, val), val env) {
  __builtin_unwind_init(); /* the GC must see the registers in the copy */
  cont *k = new_cont();
  if (setjmp(k->regs)) return current->arg;
  memcpy(k->data, k->top, k->size);
  return f(k, env);
}

static NOINLINE UNUSED _Noreturn void restore_stack(cont *k) {
  base = k->base;
  current = k;
  memcpy(k->top, k->data, k->size);
  longjmp(k->regs, 1);
}

static NOINLINE UNUSED _Noreturn void restore(val c, val v) {
  cont *k = c;
  char *here = __builtin_frame_address(0);
  k->arg = v;
  if (here > k->top - 256) { /* do not overwrite our own frame */
    volatile char *p = alloca(here - k->top + 512);
    p[0] = 0;
  }
  restore_stack(k);
}

/* Recursive functions may need a lot of stack. The blocks have at most [max]
   words. */
static UNUSED void pml_init(char **argv, UNUSED int max) {
  const rlim_t want = (rlim_t)16 << 30;
  struct rlimit r;
  if (!getenv("PML_STACK") && getrlimit(RLIMIT_STACK, &r) == 0
      && r.rlim_cur != RLIM_INFINITY && r.rlim_cur < want) {
    r.rlim_cur = r.rlim_max == RLIM_INFINITY || r.rlim_max > want ? want : r.rlim_max;
    setenv("PML_STACK", "1", 1);
    if (setrlimit(RLIMIT_STACK, &r) == 0) execv("/proc/self/exe", argv);
  }
#ifndef PML_NOGC
  /* the C compiler may leave pointers inside blocks in the copies of the stack */
  GC_set_all_interior_pointers(0);
  GC_INIT();
  GC_expand_hp(4 << 20); /* with a tiny heap, there are too many collections */
  for (int i = 1; i <= max; i++) GC_register_displacement(i * sizeof(val));
#endif
}
