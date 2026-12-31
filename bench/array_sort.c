// The stable sort of OCaml: a merge sort, with insertions for the small parts.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define SIZE 1000000
#define CUTOFF 5
static int cmp(long x, long y) { return x < y ? -1 : x > y; }
typedef int (*order)(long, long);
static void merge(order cmp, long *a, long i1, long n1, long *b, long i2, long n2, long *d, long k) {
  long e1 = i1 + n1, e2 = i2 + n2, x = a[i1], y = b[i2];
  for (;;)
    if (cmp(x, y) <= 0) {
      d[k++] = x;
      if (++i1 == e1) { memmove(d + k, b + i2, (e2 - i2) * sizeof(long)); return; }
      x = a[i1];
    } else {
      d[k++] = y;
      if (++i2 == e2) { memmove(d + k, a + i1, (e1 - i1) * sizeof(long)); return; }
      y = b[i2];
    }
}
static void insertion(order cmp, long *a, long i, long *d, long k, long n) {
  for (long p = 0; p < n; p++) {
    long x = a[i + p], j = k + p;
    for (; j > k && cmp(d[j - 1], x) > 0; j--) d[j] = d[j - 1];
    d[j] = x;
  }
}
static void sort_to(order cmp, long *a, long i, long *d, long k, long n) {
  if (n <= CUTOFF) { insertion(cmp, a, i, d, k, n); return; }
  long n1 = n / 2, n2 = n - n1;
  sort_to(cmp, a, i + n1, d, k + n1, n2);
  sort_to(cmp, a, i, a, i + n2, n1);
  merge(cmp, a, i + n2, n1, d, k + n1, n2, d, k);
}
static void stable_sort(order cmp, long *a, long n) {
  if (n <= CUTOFF) { insertion(cmp, a, 0, a, 0, n); return; }
  long n1 = n / 2, n2 = n - n1, *t = malloc(n2 * sizeof(long));
  sort_to(cmp, a, n1, t, 0, n2);
  sort_to(cmp, a, 0, a, n2, n1);
  merge(cmp, a, n2, n1, t, 0, n2, a, 0);
  free(t);
}
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
int main(void) {
  long acc = 0, x = 7654321;
  for (int k = 0; k < 10; k++, x += 1234) {
    long *t = malloc(SIZE * sizeof(long));
    for (long i = 0; i < SIZE; i++) t[i] = (i * x + 7 * (i / 3)) % 1000003;
    stable_sort(cmp, t, SIZE);
    for (long i = 0; i < SIZE; i++) acc = (acc * 31 + t[i]) & 1099511627775;
    free(t);
  }
  print_digits(acc); puts("");
}
