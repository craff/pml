#include <stdio.h>
#include "pool.h"
#define SIZE 2000
static unsigned long t[SIZE];
static void row(int y) {
  double half = SIZE / 2., ci = y / half - 1.;
  unsigned long acc = 0;
  for (int x = SIZE - 1; x >= 0; x--) {
    double cr = x / half - 1.5, zr = 0, zi = 0, d = 0;
    int n = 50;
    while (n > 0) {
      zi = 2 * zr * zi + ci; zr = d + cr;
      double tr = zr * zr, ti = zi * zi;
      if (!(tr + ti <= 4)) break;
      d = tr - ti; n--;
    }
    acc += n == 0;
  }
  t[y] = acc;
}
static void program(void) {
  parallel_for(SIZE, 10, row);
  unsigned long acc = 0;
  for (int i = 0; i < SIZE; i++) acc += t[i];
  printf("%lu\n", acc);
}
int main(void) { run_pool(program); }
