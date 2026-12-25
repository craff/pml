/* Random test of the runtime with several threads: see stress.sh.

   Usage: stress SEED STEPS

   Each thread changes a few roots at random: it creates blocks, reads their fields,
   forces lazy values and starts tasks which do the same. The blocks are:
   - nodes [h, child, ...] where [h] is computed from the [h] of the children;
   - boxes [h, BOX, lazy value] whose result must be a node with the same [h].
   A block that is freed too early, or not updated, gives a wrong value of [h]. */
#define PARALLEL
#define GC_TEST 1
#define PAUSE() random_pause()
static void random_pause(void);
#include "../../src/compiler/runtime.c"
#include <signal.h>

#define ROOTS 10
#define BOX ATOM(-7)
#define LEAF 17
#define MAX_DEPTH 3           /* of the tasks */
#define TIMEOUT 60            /* seconds, then it is a deadlock */

/* Called before each atomic access. The thread of the major GC, which has no shadow
   stack, and the private collections are slower: more things happen at the same time. */
static void random_pause(void) {
  static __thread unsigned long r;
  if (!r) r = (unsigned long)&r * 2654435761u ^ getpid();
  r ^= r << 13; r ^= r >> 7; r ^= r << 17;
  unsigned n = r % 2000;
  int slow = world.nb > 1 && (!self.stack || self.private);
  if (n < (slow ? 100 : 4)) usleep(r % 60);
  else if (n < 24) sched_yield();
}

static void error(const char *msg) {
  fprintf(stderr, "error: %s\n", msg);
  _exit(1);
}

static void on_signal(int s) {
  static const char deadlock[] = "error: timeout\n", crash[] = "error: crash\n";
  const char *msg = s == SIGALRM ? deadlock : crash;
  if (write(2, msg, strlen(msg)) < 0) _exit(3);
  _exit(2);
}

static unsigned next(unsigned *s) {
  *s ^= *s << 13; *s ^= *s >> 17; *s ^= *s << 5;
  return *s;
}

static long mix(long a, long b) {
  return ((a * 1000003) ^ (b + 0x9e3779b9)) & 0xffffffffffL;
}
static long hash(val v) { return ATOM_INDEX(F(v)[0]); }
static int is_block(val v) { return v && !IS_ATOMIC(v); }
static size_t size_of(val v) {
  word w = LOAD(&W(v));
  return WSIZE(w & 1 ? w : LOAD(&W(w)));
}
static int is_box(val v) { return size_of(v) == 3 && F(v)[1] == BOX; }

/* Check a value, and what it contains down to some depth. */
static void check(val v, int depth) {
  if (!is_block(v)) error("not a block");
  size_t n = size_of(v);
  if (n < 1 || n > 4) error("wrong size");
  if (is_box(v)) {
    val z = F(v)[2];
    if (!depth || !is_done(z)) return;
    val r = result(z);
    if (!is_block(r) || hash(r) != hash(v)) error("wrong result");
    check(r, depth - 1);
    return;
  }
  long h = LEAF;
  for (size_t i = 1; i < n; i++) {
    val c = F(v)[i];
    if (!is_block(c) || !IS_ATOMIC(F(c)[0])) error("wrong child");
    h = mix(h, hash(c));
    if (depth) check(c, depth - 1);
  }
  if (h != hash(v)) error("wrong hash");
}

static val force(val z, val *top) { return ((fun)F(z)[0])(UNIT, z, top); }

static val force_box(val v, val *top) {
  long h = hash(v);
  val r = force(F(v)[2], top);
  if (!is_block(r) || hash(r) != h) error("wrong value of a lazy block");
  check(r, 3);
  return r;
}

static val leaf(val *top) {
  if (FULL(2)) pml_gc(top, 2 * sizeof(val));
  val v = alloc(1, VALUES);
  F(v)[0] = ATOM(LEAF);
  return v;
}

/* Code of the lazy value of a box: a node with the child [env[3]]. */
static val lazy_code(val x, val env, val *top) {
  if (is_done(env)) return result(env);
  if (!take_task(env)) return wait_task(env, top);
  val child = F(env)[3];
  start_lazy(env);
  top[0] = env;
  top[1] = child;
  top[2] = FRAME(2);
  if (FULL(3)) pml_gc(top + 3, 3 * sizeof(val));
  env = top[0];
  child = top[1];
  val v = alloc(2, VALUES);
  F(v)[1] = child;
  F(v)[0] = ATOM(mix(LEAF, hash(child)));
  set_lazy(env, v);
  return v;
}

static val run(val *top, unsigned seed, int steps, int depth);

/* Code of a task: [env[3]] and [env[4]] give the roots, [env[5]] the seed and the
   depth. */
static val task_code(val x, val env, val *top) {
  if (is_done(env)) return result(env);
  if (!take_task(env)) return wait_task(env, top);
  val a = F(env)[3], b = F(env)[4];
  long k = ATOM_INDEX(F(env)[5]);
  start_lazy(env);
  top[0] = env;
  top[1] = FRAME(1);
  val *roots = top + 2;
  for (int i = 0; i < ROOTS; i++) {
    val c = i < 2 ? UNIT : roots[i - 2];
    size_t n = c ? size_of(c) : 0;
    roots[i] = n > 1 && !is_box(c) ? F(c)[1 + i % (n - 1)] : i & 1 ? a : b;
  }
  val r = run(roots, (unsigned)(k >> 3) | 1, 40, k & 7);
  env = top[0];
  set_lazy(env, r);
  return r;
}

/* The roots are [top[0]], ..., [top[ROOTS - 1]]. They are changed in place, so the age
   of their frame, and of the frame above, must be reset. */
static val run(val *roots, unsigned seed, int steps, int depth) {
  val *top = roots + ROOTS + 1;
#define ROOT roots[next(&seed) % ROOTS]
#define RESET() roots[ROOTS] = FRAME(ROOTS)
  while (steps--) {
    unsigned op = next(&seed) % 100;
    val *x = &ROOT, *y = &ROOT, *z = &ROOT;
    RESET();
    if (op < 30) {                    /* new node */
      if (FULL(5)) pml_gc(top, 5 * sizeof(val));
      int n = next(&seed) % 4;
      val v = alloc(n + 1, VALUES);
      long h = LEAF;
      for (int i = 1; i <= n; i++) {
        F(v)[i] = ROOT;
        h = mix(h, hash(F(v)[i]));
      }
      F(v)[0] = ATOM(h);
      *x = v;
    } else if (op < 60) {             /* read a field */
      check(*x, 3);
      size_t n = size_of(*x);
      if (n > 1 && !is_box(*x)) *y = F(*x)[1 + next(&seed) % (n - 1)];
    } else if (op < 72) {             /* new box */
      if (FULL(9)) pml_gc(top, 9 * sizeof(val));
      val l = alloc(4, LAZY), v = alloc(3, VALUES);
      F(l)[0] = (val)lazy_code;
      F(l)[1] = F(l)[2] = UNIT;
      F(l)[3] = *y;
      F(v)[0] = ATOM(mix(LEAF, hash(*y)));
      F(v)[1] = BOX;
      F(v)[2] = l;
      *x = v;
    } else if (op < 86) {             /* force a box */
      if (is_box(*x)) *y = force_box(*x, top);
    } else if (op < 95 && depth < MAX_DEPTH) {
      /* start a task, and use the same values before its result */
      if (FULL(7)) pml_gc(top, 7 * sizeof(val));
      val t = alloc(6, LAZY);
      F(t)[0] = (val)task_code;
      F(t)[1] = F(t)[2] = UNIT;
      F(t)[3] = *y;
      F(t)[4] = *z;
      F(t)[5] = ATOM((long)(next(&seed) & 0xffffff) << 3 | (depth + 1));
      spawn(t);
      top[0] = t;
      for (int i = 0; i < 20; i++) {
        top[1] = FRAME(1);
        val *p = &ROOT, *q = &ROOT;
        if (i % 3 == 0 && is_box(*p)) force_box(*p, top + 2);
        else {
          if (FULL(3)) pml_gc(top + 2, 3 * sizeof(val));
          val v = alloc(2, VALUES);
          F(v)[1] = *p;
          F(v)[0] = ATOM(mix(LEAF, hash(*p)));
          *q = v;
          RESET();
        }
      }
      val r = force(top[0], top);
      check(r, 1);
      *x = r;
    } else if (op < 97) *x = leaf(top);
    RESET();
  }
  return ROOT;
}

int main(int argc, char **argv) {
  if (argc != 3) {
    fprintf(stderr, "usage: %s SEED STEPS\n", argv[0]);
    return 3;
  }
  val *roots = pml_init(argv);
  signal(SIGALRM, on_signal);
  signal(SIGSEGV, on_signal);
  signal(SIGBUS, on_signal);
  signal(SIGABRT, on_signal);
  alarm(TIMEOUT);
  val v = leaf(roots);
  for (int i = 0; i < ROOTS; i++) roots[i] = v;
  check(run(roots, atoi(argv[1]) * 7919u + 1, atoi(argv[2]), 0), 3);
  exit(0);
}
