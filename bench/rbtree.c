// The same functional insertion as the other versions: each node on the path is allocated again,
// and the old one is freed.
#include <stdio.h>
#include <stdlib.h>
typedef struct tree { struct tree *l, *r; long k; char v, red; } tree;
static tree *node(int red, tree *l, long k, int v, tree *r) {
  tree *t = malloc(sizeof(tree)); *t = (tree){ l, r, k, v, red }; return t;
}
static tree take(tree *t) { tree n = *t; free(t); return n; }
static int is_red(tree *t) { return t && t->red; }
static tree *balance_left(tree *l, long k, int v, tree *r) {
  if (is_red(l) && is_red(l->l)) {
    tree a = take(l), b = take(a.l);
    return node(1, node(0, b.l, b.k, b.v, b.r), a.k, a.v, node(0, a.r, k, v, r));
  }
  if (is_red(l) && is_red(l->r)) {
    tree a = take(l), b = take(a.r);
    return node(1, node(0, a.l, a.k, a.v, b.l), b.k, b.v, node(0, b.r, k, v, r));
  }
  return node(0, l, k, v, r);
}
static tree *balance_right(tree *l, long k, int v, tree *r) {
  if (is_red(r) && is_red(r->l)) {
    tree a = take(r), b = take(a.l);
    return node(1, node(0, l, k, v, b.l), b.k, b.v, node(0, b.r, a.k, a.v, a.r));
  }
  if (is_red(r) && is_red(r->r)) {
    tree a = take(r), b = take(a.r);
    return node(1, node(0, l, k, v, a.l), a.k, a.v, node(0, b.l, b.k, b.v, b.r));
  }
  return node(0, l, k, v, r);
}
static tree *ins(tree *t, long k, int v) {
  if (!t) return node(1, 0, k, v, 0);
  tree n = take(t);
  if (n.red) {
    if (k < n.k) return node(1, ins(n.l, k, v), n.k, n.v, n.r);
    if (n.k < k) return node(1, n.l, n.k, n.v, ins(n.r, k, v));
    return node(1, n.l, k, v, n.r);
  }
  if (k < n.k) return balance_left(ins(n.l, k, v), n.k, n.v, n.r);
  if (n.k < k) return balance_right(n.l, n.k, n.v, ins(n.r, k, v));
  return node(0, n.l, k, v, n.r);
}
static tree *insert(tree *t, long k, int v) {
  tree n = take(ins(t, k, v));
  return node(0, n.l, n.k, n.v, n.r);
}
static long count(tree *t) { return t ? count(t->l) + count(t->r) + t->v : 0; }
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
int main(void) {
  tree *t = 0;
  long x = 1;
  for (int i = 0; i < 1048576; i++) {
    t = insert(t, x / 1024, x % 10 == 0);
    x = (x * 1103515245 + 12345) % 2147483648;
  }
  print_digits(count(t)); puts("");
}
