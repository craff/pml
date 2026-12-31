// Unary integers: a number is a list of cells without any value. The cells that are not used any more are freed.
#include <stdio.h>
#include <stdlib.h>
typedef struct nat { struct nat *pred; } nat;
static nat *succ(nat *p) { nat *n = malloc(sizeof(nat)); n->pred = p; return n; }
static nat *of_int(int k) { nat *n = 0; while (k--) n = succ(n); return n; }
static void free_nat(nat *n) { while (n) { nat *p = n->pred; free(n); n = p; } }

// A copy of [n], followed by the cells of [m].
static nat *add(nat *n, nat *m) {
  nat *r, **last = &r;
  for (; n; n = n->pred) { *last = malloc(sizeof(nat)); last = &(*last)->pred; }
  *last = m;
  return r;
}
static nat *mul(nat *n, nat *m) { return n ? add(m, mul(n->pred, m)) : 0; }
static nat *fact(nat *n) {
  if (!n) return succ(0);
  nat *f = fact(n->pred), *r = mul(n, f);
  free_nat(f);
  return r;
}
// The cells of [n] are used for the result.
static nat *mod(nat *n, nat *m) {
  for (;;) {
    nat *p = n, *q = m;
    while (p && q) { p = p->pred; q = q->pred; }
    if (q) return n;
    while (n != p) { nat *next = n->pred; free(n); n = next; }
    if (!n) return 0;
  }
}
int main(void) {
  nat *acc = 0, *seven = of_int(7), *eight = of_int(8);
  for (int i = 0; i < 100; i++) {
    nat *f = fact(eight), *s = add(f, acc);
    free_nat(f);
    acc = mod(s, seven);
  }
  for (nat *n = acc; n; n = n->pred) putchar('S');
  puts("0");
}
