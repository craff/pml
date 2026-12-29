#include <stdio.h>
#include "pool.h"
#define N 13
static int safe(long *queens, long q, int k) {
  for (long d = 1; d <= k; d++) {
    long x = queens[k - d];
    if (q == x || q == x + d || q + d == x) return 0;
  }
  return 1;
}
static long count(long *queens, int k) {
  if (k == N) return 1;
  long n = 0;
  for (long q = N; q > 0; q--)
    if (safe(queens, q, k)) { queens[k] = q; n += count(queens, k + 1); }
  return n;
}
static long results[N * N];
static void start(int i) {
  long queens[N];
  queens[0] = i / N + 1;
  if (safe(queens, i % N + 1, 1)) { queens[1] = i % N + 1; results[i] = count(queens, 2); }
}
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
static void program(void) {
  long n = 0;
  parallel_for(N * N, 1, start);
  for (int i = 0; i < N * N; i++) n += results[i];
  print_digits(n); puts("");
}
int main(void) { run_pool(program); }
