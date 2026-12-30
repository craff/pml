#include <stdio.h>
#include "pool.h"
// A task computes at the end of a deep recursion, while the others allocate small trees.
typedef struct tree { struct tree *l, *r; } tree;
static tree *make(int d) {
  tree *t = malloc(sizeof(tree));
  t->l = d ? make(d - 1) : 0;
  t->r = d ? make(d - 1) : 0;
  return t;
}
static long count(tree *t) { return t ? count(t->l) + count(t->r) + 1 : 0; }
static void release(tree *t) {
  if (t) { release(t->l); release(t->r); free(t); }
}
static long trees(int k, int d) {
  if (k) return trees(k - 1, d) + trees(k - 1, d);
  tree *t = make(d);
  long n = count(t);
  release(t);
  return n;
}
static long spin(long n, long x) {
  for (; n; n--) x = (x * 1103515245 + 12345) & 2147483647;
  return x;
}
static long deep(long n, long x) {
  return n ? (deep(n - 1, x) * 31 + n) % 1099511627776 : spin(400000000, x);
}
static long job(long i) { return i == 15 ? deep(300000, 1) : trees(14, 8); }
// The tasks from i to i + 2^p - 1.
typedef struct { task t; int p; long i, n; } jobs_task;
static void jobs(task *t) {
  jobs_task *a = (jobs_task *)t;
  if (!a->p) { a->n = job(a->i); return; }
  jobs_task x = { .p = a->p - 1, .i = a->i }, y = { .p = a->p - 1, .i = a->i + (1 << (a->p - 1)) };
  fork_task(&x.t, jobs);
  jobs(&y.t);
  join_task(&x.t);
  a->n = (x.n * 31 + y.n) % 1099511627776;
}
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
static void program(void) {
  jobs_task t = { .p = 4 };
  jobs(&t.t);
  print_digits(t.n); puts("");
}
int main(void) { run_pool(program); }
