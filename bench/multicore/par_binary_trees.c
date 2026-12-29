#include <stdio.h>
#include "pool.h"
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
typedef struct { task t; int p, k, d; long n; } trees_task;
static void par_trees(task *t) {
  trees_task *a = (trees_task *)t;
  if (!a->p || !a->k) { a->n = trees(a->k, a->d); return; }
  trees_task x = { .p = a->p - 1, .k = a->k - 1, .d = a->d }, y = x;
  fork_task(&x.t, par_trees);
  par_trees(&y.t);
  join_task(&x.t);
  a->n = x.n + y.n;
}
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
static void program(void) {
  tree *live = make(20);
  long acc = 0;
  for (int d = 19, k = 2; d >= 0; d--, k++) {
    trees_task t = { .p = 5, .k = k, .d = d };
    par_trees(&t.t);
    acc = (acc * 31 + t.n) % 1099511627776;
  }
  print_digits(acc + count(live)); puts("");
  release(live);
}
int main(void) { run_pool(program); }
