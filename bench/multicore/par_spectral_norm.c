#include <stdio.h>
#include <math.h>
#include "pool.h"
#define SIZE 2000
static double u[SIZE], v[SIZE], w[SIZE], *from, *to;
static double a(long i, long j) { return 1. / (double)((i + j) * (i + j + 1) / 2 + i + 1); }
static void line(int i) {
  double s = 0; for (long j = SIZE - 1; j >= 0; j--) s += a(i, j) * from[j]; to[i] = s; }
static void line_t(int i) {
  double s = 0; for (long j = SIZE - 1; j >= 0; j--) s += a(j, i) * from[j]; to[i] = s; }
static void both(double *x, double *y) {
  from = x; to = w; parallel_for(SIZE, 50, line);
  from = w; to = y; parallel_for(SIZE, 50, line_t);
}
static double dot(double *x, double *y) {
  double s = 0; for (int i = SIZE - 1; i >= 0; i--) s += x[i] * y[i]; return s; }
static void program(void) {
  for (int i = 0; i < SIZE; i++) u[i] = 1;
  for (int k = 0; k < 10; k++) { both(u, v); both(v, u); }
  printf("%a\n", sqrt(dot(u, v) / dot(v, v)));
}
int main(void) { run_pool(program); }
