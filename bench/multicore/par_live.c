#include <stdio.h>
#include "pool.h"
// A task builds a large search tree that stays, while the others allocate small trees.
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
// The path to the new key is copied, as in the other languages, and the old one is not used any more.
typedef struct search { struct search *less; long key; struct search *more; } search;
static search *insert(search *t, long k) {
  search *n = malloc(sizeof(search));
  if (!t) { n->less = n->more = 0; n->key = k; return n; }
  *n = *t;
  free(t);
  if (k < n->key) n->less = insert(n->less, k);
  else if (n->key < k) n->more = insert(n->more, k);
  return n;
}
static long hash(search *t, long acc) {
  return t ? hash(t->more, (hash(t->less, acc) * 31 + t->key) % 1099511627776) : acc;
}
static void release_search(search *t) {
  if (t) { release_search(t->less); release_search(t->more); free(t); }
}
static long live(void) {
  search *t = 0;
  long x = 1;
  for (int n = 0; n < 200000; n++, x = (x * 1103515245 + 12345) & 2147483647) t = insert(t, x);
  x = hash(t, 0);
  release_search(t);
  return x;
}
static long job(long i) { return i == 15 ? live() : trees(14, 8); }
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
