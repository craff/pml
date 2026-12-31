// The same lists of lists as the other versions: the solutions share their ends, so they are not freed.
#include <stdio.h>
#include <stdlib.h>
typedef struct queens { long q; struct queens *next; } queens;
typedef struct sols { queens *s; struct sols *next; } sols;
static int safe(long q, long d, queens *l) {
  for (; l; l = l->next, d++)
    if (q == l->q || q == l->q + d || q + d == l->q) return 0;
  return 1;
}
static sols *add_queens(long q, queens *l, sols *acc) {
  for (; q; q--)
    if (safe(q, 1, l)) {
      queens *s = malloc(sizeof(queens)); *s = (queens){ q, l };
      sols *r = malloc(sizeof(sols)); *r = (sols){ s, acc };
      acc = r;
    }
  return acc;
}
static sols *find(long n, long k) {
  if (!k) { sols *r = malloc(sizeof(sols)); *r = (sols){ 0, 0 }; return r; }
  sols *acc = 0;
  for (sols *l = find(n, k - 1); l; ) {
    acc = add_queens(n, l->s, acc);
    sols *next = l->next; free(l); l = next;
  }
  return acc;
}
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
int main(void) {
  long n = 0;
  for (sols *l = find(13, 13); l; l = l->next) n++;
  print_digits(n); puts("");
}
