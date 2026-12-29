#include <stdio.h>
#define SIZE 10
static long p[SIZE], q[SIZE], max, sum;
static int even = 1;
static void visit(void) {
  for (int i = 0; i < SIZE; i++) q[i] = p[i];
  long n = 0;
  for (long x; (x = q[0]); n++)
    for (long i = 0; i < (x + 1) / 2; i++) {
      long y = q[i]; q[i] = q[x - i]; q[x - i] = y;
    }
  if (n > max) max = n;
  sum += even ? n : -n;
  even = !even;
}
static void perms(int d) {
  if (!d) { visit(); return; }
  for (int k = 0; k <= d; k++) {
    perms(d - 1);
    long x = p[0];
    for (int i = 0; i < d; i++) p[i] = p[i + 1];
    p[d] = x;
  }
}
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
int main(void) {
  for (int i = 0; i < SIZE; i++) p[i] = i;
  perms(SIZE - 1);
  print_digits(max); puts(""); print_digits(sum); puts("");
}
