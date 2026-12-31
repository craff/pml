// Each list is split and merged by one thread, as in bench/par_sort.pml.
// The list is copied before each sort, which then only changes its links.
#include <stdio.h>
#include "pool.h"
typedef unsigned long u64;
typedef struct list { u64 x; struct list *next; } list;

static list *merge(list *l1, list *l2) {
  list *first, **last = &first;
  while (l1 && l2) {
    if (l1->x <= l2->x) { *last = l1; last = &l1->next; l1 = l1->next; }
    else { *last = l2; last = &l2->next; l2 = l2->next; }
  }
  *last = l1 ? l1 : l2;
  return first;
}
static void split(list *l, list **left, list **right) {
  list *a = 0, *b = 0;
  while (l) {
    list *next = l->next;
    l->next = b;
    b = a;
    a = l;
    l = next;
  }
  *left = a;
  *right = b;
}
static list *msort(int k, list *l) {
  if (!k) return l;
  list *left, *right;
  split(l, &left, &right);
  left = msort(k - 1, left);
  return merge(left, msort(k - 1, right));
}
typedef struct { task t; int d, k; list *l; } sort_task;
static void par_sort(task *t) {
  sort_task *p = (sort_task *)t;
  if (!p->d || !p->k) { p->l = msort(p->k, p->l); return; }
  sort_task left = { .d = p->d - 1, .k = p->k - 1 }, right = left;
  split(p->l, &left.l, &right.l);
  fork_task(&left.t, par_sort);
  par_sort(&right.t);
  join_task(&left.t);
  p->l = merge(left.l, right.l);
}

static void print_digits(u64 n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
static void program(void) {
  list *l = 0;
  u64 x = 1, acc = 0;
  for (int i = 0; i < 1 << 20; i++) {
    list *c = malloc(sizeof(list));
    *c = (list){ x, l };
    l = c;
    x = (x * 1103515245 + 12345) % 2147483648;
  }
  for (int n = 0; n < 3; n++) {
    sort_task p = { .d = 6, .k = 20 };
    list **last = &p.l;
    for (list *c = l; c; c = c->next) {
      *last = malloc(sizeof(list));
      (*last)->x = c->x;
      last = &(*last)->next;
    }
    *last = 0;
    par_sort(&p.t);
    while (p.l) {
      list *next = p.l->next;
      acc = (acc * 31 + p.l->x) % 1099511627776;
      free(p.l);
      p.l = next;
    }
  }
  print_digits(acc); puts("");
}
int main(void) { run_pool(program); }
