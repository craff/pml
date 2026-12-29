#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAX 30000000
static void print_digits(unsigned long n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
int main(void) {
  char *t = malloc(MAX + 1);
  memset(t, 1, MAX + 1);
  for (long p = 2; p < 5480; p++)
    if (t[p]) for (long i = p * p; i <= MAX; i += p) t[i] = 0;
  unsigned long acc = 0;
  for (long i = MAX; i > 0; i--) if (t[i]) acc = (acc * 31 + i) % 1099511627776;
  print_digits(acc); puts("");
  free(t);
}
