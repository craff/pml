#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define SIZE 1000
static double a(long i, long j) { return 1. / (double)((i + j) * (i + j + 1) / 2 + i + 1); }
static void mult(double *v, double *r) {
  for (long i = 0; i < SIZE; i++) {
    double s = 0; for (long j = 0; j < SIZE; j++) s += a(i,j) * v[j]; r[i] = s; }
}
static void mult_t(double *v, double *r) {
  for (long i = 0; i < SIZE; i++) {
    double s = 0; for (long j = 0; j < SIZE; j++) s += a(j,i) * v[j]; r[i] = s; }
}
int main(void) {
  static double u[SIZE], v[SIZE], t[SIZE];
  for (long i = 0; i < SIZE; i++) u[i] = 1;
  for (int k = 0; k < 10; k++) { mult(u, t); mult_t(t, v); mult(v, t); mult_t(t, u); }
  double vbv = 0, vv = 0;
  for (long i = 0; i < SIZE; i++) { vbv += u[i] * v[i]; vv += v[i] * v[i]; }
  printf("%lu\n", (unsigned long)(sqrt(vbv / vv) * 1e15));
}
