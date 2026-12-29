#include <search.h>
#include <stdio.h>
#include <stdlib.h>
typedef struct { long k; int v; } item;
static int compare(const void *a, const void *b) {
  long x = ((item *)a)->k, y = ((item *)b)->k;
  return (x > y) - (x < y);
}
static long total;
static void visit(const void *p, VISIT which, int depth) {
  (void)depth;
  if (which == postorder || which == leaf) total += (*(item **)p)->v;
}
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
int main(void) {
  void *root = 0;
  long x = 1;
  for (int i = 0; i < 1048576; i++) {
    item *e = malloc(sizeof(item));
    *e = (item){ x / 1024, x % 10 == 0 };
    item *found = *(item **)tsearch(e, &root, compare);
    if (found != e) { found->v = e->v; free(e); }
    x = (x * 1103515245 + 12345) % 2147483648;
  }
  twalk(root, visit);
  print_digits(total); puts("");
}
