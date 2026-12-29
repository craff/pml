#include <stdio.h>
#include "pool.h"
typedef unsigned long u64;
typedef u64 op(u64, u64);
typedef u64 fun(u64);

static u64 fold(op *o, fun *f, int k, u64 size, u64 a) {
  if (!k) return f(a);
  u64 half = size / 2;
  return o(fold(o, f, k - 1, half, a), fold(o, f, k - 1, half, a + half));
}
typedef struct { task t; int d; op *o; fun *f; int k; u64 size, a, result; } fold_task;
static void par_fold(task *t) {
  fold_task *p = (fold_task *)t;
  if (!p->d || !p->k) { p->result = fold(p->o, p->f, p->k, p->size, p->a); return; }
  u64 half = p->size / 2;
  fold_task x = { .d = p->d - 1, .o = p->o, .f = p->f, .k = p->k - 1, .size = half, .a = p->a };
  fold_task y = x;
  y.a += half;
  fork_task(&x.t, par_fold);
  par_fold(&y.t);
  join_task(&x.t);
  p->result = p->o(x.result, y.result);
}

static u64 collatz(u64 x) {
  u64 n = 0;
  for (; x > 1; n++) x = x % 2 ? 3 * x + 1 : x / 2;
  return n;
}
static u64 add(u64 x, u64 y) { return x + y; }
static void print_digits(u64 n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
static void program(void) {
  fold_task p = { .d = 8, .o = add, .f = collatz, .k = 22, .size = 4194304, .a = 1 };
  par_fold(&p.t);
  print_digits(p.result); puts("");
}
int main(void) { run_pool(program); }
