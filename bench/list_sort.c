// The sort of lists of OCaml: merges in one order or in the other, without splitting. The cells of
// the intermediate lists are freed when they are read.
#include <stdio.h>
#include <stdlib.h>
typedef struct list { long x; struct list *next; } list;
static list *cons(long x, list *l) { list *r = malloc(sizeof(list)); *r = (list){ x, l }; return r; }
static int cmp(long x, long y) { return x < y ? -1 : x > y; }
typedef int (*order)(long, long);
static list *rev_append(list *l, list *acc) {
  while (l) { list c = *l; free(l); acc = cons(c.x, acc); l = c.next; }
  return acc;
}
// up: from increasing lists to a decreasing one
static list *rev_merge(order cmp, int up, list *a, list *b) {
  list *acc = 0;
  while (a && b) {
    int c = cmp(a->x, b->x);
    if (up ? c <= 0 : c > 0) { list n = *a; free(a); acc = cons(n.x, acc); a = n.next; }
    else { list n = *b; free(b); acc = cons(n.x, acc); b = n.next; }
  }
  return rev_append(a ? a : b, acc);
}
// Sort the first n elements of *l, in increasing order if up, and move *l after them.
static list *sort(order cmp, int up, long n, list **l) {
  #define LT(x, y) (up ? cmp(x, y) <= 0 : cmp(x, y) > 0)
  if (n == 2) {
    long x = (*l)->x, y = (*l)->next->x; *l = (*l)->next->next;
    return LT(x, y) ? cons(x, cons(y, 0)) : cons(y, cons(x, 0));
  }
  if (n == 3) {
    long x = (*l)->x, y = (*l)->next->x, z = (*l)->next->next->x; *l = (*l)->next->next->next;
    if (LT(x, y)) {
      if (LT(y, z)) return cons(x, cons(y, cons(z, 0)));
      if (LT(x, z)) return cons(x, cons(z, cons(y, 0)));
      return cons(z, cons(x, cons(y, 0)));
    }
    if (LT(x, z)) return cons(y, cons(x, cons(z, 0)));
    if (LT(y, z)) return cons(y, cons(z, cons(x, 0)));
    return cons(z, cons(y, cons(x, 0)));
  }
  list *a = sort(cmp, !up, n / 2, l), *b = sort(cmp, !up, n - n / 2, l);
  return rev_merge(cmp, !up, a, b);
}
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
int main(void) {
  list *l = 0;
  long x = 1;
  unsigned long acc = 0;
  for (int i = 0; i < 1 << 20; i++) { l = cons(x, l); x = (x * 1103515245 + 12345) % 2147483648; }
  for (int k = 0; k < 3; k++) {
    list *m = l;
    for (list *s = sort(cmp, 1, 1 << 20, &m); s; ) {
      list c = *s; free(s); acc = (acc * 31 + c.x) % 1099511627776; s = c.next; }
  }
  print_digits(acc); puts("");
}
