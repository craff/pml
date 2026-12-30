#include <stdio.h>
#include "pool.h"
#define SIZE 1200
static double a[SIZE][SIZE];
static int k;
static void row(int n) {
  int i = k + 1 + n;
  double f = a[i][k] / a[k][k];
  for (int j = k + 1; j < SIZE; j++) a[i][j] -= f * a[k][j];
  a[i][k] = f;
}
static void program(void) {
  for (unsigned long i = 0; i < SIZE; i++)
    for (unsigned long j = 0; j < SIZE; j++)
      a[i][j] = (double)((i * i * 7919 + j * 7907 + i * j) % 1000) / 10 + 1 + (i == j ? 1000 : 0);
  for (k = 0; k < SIZE - 1; k++) parallel_for(SIZE - k - 1, (SIZE - k + 30) / 32, row);
  double s = 0;
  for (int i = SIZE - 1; i >= 0; i--) for (int j = SIZE - 1; j >= 0; j--) s += a[i][j];
  printf("%a\n", s);
}
int main(void) { run_pool(program); }
