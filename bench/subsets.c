// All the lists of 20 booleans. The lists share their ends, so nothing is freed.
#include <stdio.h>
#include <stdlib.h>
typedef struct bools { int b; struct bools *next; } bools;
typedef struct lists { bools *x; struct lists *next; } lists;
static bools *cons(int b, bools *l) { bools *r = malloc(sizeof(bools)); *r = (bools){ b, l }; return r; }
typedef bools *(*function)(bools *);
static bools *add_true(bools *l) { return cons(1, l); }
static bools *add_false(bools *l) { return cons(0, l); }
static lists *map(function f, lists *l) {
  lists *r, **last = &r;
  for (; l; l = l->next) { *last = malloc(sizeof(lists)); (*last)->x = f(l->x); last = &(*last)->next; }
  *last = 0;
  return r;
}
static lists *append(lists *l, lists *m) {
  lists *r, **last = &r;
  for (; l; l = l->next) { *last = malloc(sizeof(lists)); (*last)->x = l->x; last = &(*last)->next; }
  *last = m;
  return r;
}
static lists *all(int n) {
  if (!n) { lists *r = malloc(sizeof(lists)); *r = (lists){ 0, 0 }; return r; }
  lists *l = all(n - 1), *t = map(add_true, l);
  return append(t, map(add_false, l));
}
static int parity(bools *l) { int r = 0; for (; l; l = l->next) r ^= l->b; return r; }
int main(void) {
  int b = 1;
  for (lists *l = all(20); l; l = l->next) b ^= parity(l->x);
  puts(b ? "true" : "false");
}
