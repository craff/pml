#include <stdio.h>
#define SIZE 1000
#define LIMIT 100
typedef double real;
static unsigned long count(void) {
  unsigned long sum = 0;
  for (int i = SIZE; i > 0; i--)
    for (int j = SIZE; j > 0; j--) {
      real a = (real)3 * (real)j / (real)SIZE - (real)2;
      real b = (real)2 * (real)i / (real)SIZE - (real)1;
      real x = 0, y = 0; int n = LIMIT;
      while (n > 0 && x * x + y * y <= 4) {
        real z = x * x - y * y + a; y = 2 * (x * y) + b; x = z; n--;
      }
      sum += n;
    }
  return sum;
}
int main(void) { printf("%lu\n", count()); }
