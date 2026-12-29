#include <stdio.h>
#include <stdlib.h>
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
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
int main(void) {
  tree *live = make(20);
  long acc = 0;
  for (int d = 19, k = 2; d >= 0; d--, k++) acc = (acc * 31 + trees(k, d)) % 1099511627776;
  print_digits(acc + count(live)); puts("");
  release(live);
}
