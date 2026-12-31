// Insertion sort of lists of unary integers. The cells that are not used any more are freed.
#include <stdio.h>
#include <stdlib.h>
typedef struct nat { struct nat *pred; } nat;
static nat *succ(nat *p) { nat *n = malloc(sizeof(nat)); n->pred = p; return n; }
static nat *of_int(int k) { nat *n = 0; while (k--) n = succ(n); return n; }
static void free_nat(nat *n) { while (n) { nat *p = n->pred; free(n); n = p; } }
static nat *add(nat *n, nat *m) {   // a copy of [n], followed by the cells of [m]
  nat *r, **last = &r;
  for (; n; n = n->pred) { *last = malloc(sizeof(nat)); last = &(*last)->pred; }
  *last = m;
  return r;
}
static nat *mul(nat *n, nat *m) { return n ? add(m, mul(n->pred, m)) : 0; }
static int leq(nat *n, nat *m) { while (n && m) { n = n->pred; m = m->pred; } return !n; }
static nat *mod(nat *n, nat *m) {   // the cells of [n] are used for the result
  for (;;) {
    nat *p = n, *q = m;
    while (p && q) { p = p->pred; q = q->pred; }
    if (q) return n;
    while (n != p) { nat *next = n->pred; free(n); n = next; }
    if (!n) return 0;
  }
}

typedef struct list { nat *x; struct list *next; } list;
static list *cons(nat *x, list *l) { list *r = malloc(sizeof(list)); *r = (list){ x, l }; return r; }
typedef int (*order)(nat *, nat *);
static list *insert(order leq, nat *x, list *l) {
  list *first = l, **last = &first;
  while (l && !leq(x, l->x)) { last = &l->next; l = l->next; }
  *last = cons(x, l);
  return first;
}
static list *isort(order leq, list *l) { return l ? insert(leq, l->x, isort(leq, l->next)) : 0; }

int main(void) {
  nat *acc = 0, *x = succ(0), *n7 = of_int(7), *n11 = of_int(11), *n17 = of_int(17), *n101 = of_int(101);
  list *l, **last = &l;
  for (int i = 0; i < 400; i++) {
    *last = cons(x, 0);
    last = &(*last)->next;
    nat *m = mul(x, n17);
    x = mod(add(m, n11), n101);   // [n11] is shared
    n11 = of_int(11);
    free_nat(m);
  }
  for (int i = 0; i < 100; i++) {
    list *r = isort(leq, l);
    nat *s = 0, *shared = 0;        // the end of [s] is the last element that is added
    while (r) {
      list *next = r->next;
      nat *t = add(s, r->x);
      while (s != shared) { nat *p = s->pred; free(s); s = p; }
      s = t;
      shared = r->x;
      free(r);
      r = next;
    }
    nat *t = add(s, acc);
    while (s != shared) { nat *p = s->pred; free(s); s = p; }
    acc = mod(t, n7);
  }
  for (nat *n = acc; n; n = n->pred) putchar('S');
  puts("0");
}
