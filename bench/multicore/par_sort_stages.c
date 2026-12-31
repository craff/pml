// The same sort as par_sort.c, but the merges are also parallel, piece by piece, as in bench/par_sort_stages.pml.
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

// A sorted list in pieces. The next ones are computed by a task: a sort, or the end of a merge.
enum { PIECE = 4096 };
typedef struct pieces {
  task t;
  int d, k;                      // for a sort: its depth, and 2^k elements at most
  list *l1, *l2;                 // the list to sort, or the starts of the lists to merge
  struct pieces *next1, *next2;
  list *items;                   // the result
  struct pieces *next;           // null at the end
} pieces;

static pieces *new_task(pieces p, void (*run)(task *)) {
  pieces *r = malloc(sizeof(pieces));
  *r = p;
  fork_task(&r->t, run);
  return r;
}
// Take the next piece of a list. The result is false at the end.
static int next_piece(list **l, pieces **next) {
  while (!*l && *next) {
    pieces *p = *next;
    join_only(&p->t);
    *l = p->items;
    *next = p->next;
    free(p);
  }
  return *l != 0;
}
static void merge_pieces(task *t) {
  pieces *p = (pieces *)t;
  list **last = &p->items;
  for (int n = 0; n < PIECE; n++) {
    if (!next_piece(&p->l1, &p->next1)) { *last = p->l2; p->next = p->next2; return; }
    if (!next_piece(&p->l2, &p->next2)) { *last = p->l1; p->next = p->next1; return; }
    list **l = p->l1->x <= p->l2->x ? &p->l1 : &p->l2;
    *last = *l;
    last = &(*l)->next;
    *l = *last;
  }
  *last = 0;
  p->next = new_task((pieces){ .l1 = p->l1, .l2 = p->l2, .next1 = p->next1, .next2 = p->next2 }, merge_pieces);
}
static void par_sort(task *t) {
  pieces *p = (pieces *)t;
  if (!p->d || !p->k) { p->items = msort(p->k, p->l1); p->next = 0; return; }
  pieces left = { .d = p->d - 1, .k = p->k - 1 }, right = left;
  split(p->l1, &left.l1, &right.l1);
  p->l1 = p->l2 = 0;
  p->next1 = new_task(left, par_sort);
  p->next2 = new_task(right, par_sort);
  merge_pieces(t);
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
    list *copy, **last = &copy;
    for (list *c = l; c; c = c->next) {
      *last = malloc(sizeof(list));
      (*last)->x = c->x;
      last = &(*last)->next;
    }
    *last = 0;
    pieces *next = new_task((pieces){ .d = 6, .k = 20, .l1 = copy }, par_sort);
    list *r = 0;
    while (next_piece(&r, &next)) {
      list *tail = r->next;
      acc = (acc * 31 + r->x) % 1099511627776;
      free(r);
      r = tail;
    }
  }
  print_digits(acc); puts("");
}
int main(void) { run_pool(program); }
