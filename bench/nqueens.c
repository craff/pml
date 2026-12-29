#include <stdio.h>
#define N 13
static long queens[N];
static int safe(long q, int k) {
  for (long d = 1; d <= k; d++) {
    long x = queens[k - d];
    if (q == x || q == x + d || q + d == x) return 0;
  }
  return 1;
}
static long count(int k) {
  if (k == N) return 1;
  long n = 0;
  for (long q = N; q > 0; q--)
    if (safe(q, k)) { queens[k] = q; n += count(k + 1); }
  return n;
}
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
int main(void) { print_digits(count(0)); puts(""); }
