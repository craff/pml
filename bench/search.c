// Search by dichotomy, and maximum, with the order as an argument.
#include <stdio.h>
#include <stdlib.h>
#define SIZE 1000000
#define MASK ((1L << 62) - 1)
typedef int (*order)(long, long);
static int cmp(long x, long y) { return x < y ? -1 : x > y; }
static long search(order cmp, long *t, long n, long x) {
  long lo = 0, hi = n - 1;
  if (hi < lo) return -1;
  int c = cmp(t[lo], x);
  if (c >= 0) return c ? -1 : lo;
  c = cmp(t[hi], x);
  if (c <= 0) return c ? -1 : hi;
  while (hi - lo > 1) {
    long m = lo + (hi - lo) / 2;
    c = cmp(t[m], x);
    if (!c) return m;
    if (c > 0) hi = m; else lo = m;
  }
  return -1;
}
static long maximum(order cmp, long *t, long n) {
  long m = 0;
  for (long i = 1; i < n; i++) if (cmp(t[i], t[m]) > 0) m = i;
  return m;
}
static long next(long x) { return (x * 1664525 + 1013904223) & 4294967295; }
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
int main(void) {
  long *t = malloc(SIZE * sizeof(long)), x = 1;
  unsigned long acc = 0;
  for (long i = 0; i < SIZE; i++) t[i] = i;
  for (int k = 0; k < 3000000; k++, x = next(x)) {
    long i = search(cmp, t, SIZE, x % 2000000);
    acc = (i < 0 ? acc + 1 : acc * 31 + i) & MASK;
  }
  free(t); print_digits(acc); puts("");
  acc = 0; x = 1;
  for (int k = 0; k < 200; k++, x = next(x)) {
    t = malloc(SIZE * sizeof(long));
    for (long i = 0; i < SIZE; i++) t[i] = (i * x) & 1048575;
    acc = (acc * 31 + maximum(cmp, t, SIZE)) & MASK;
    free(t);
  }
  print_digits(acc); puts("");
}
