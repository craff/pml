#include <stdio.h>
#include <math.h>
#include "pool.h"
#define SIZE 1024
static struct body { double x, y, z, vx, vy, vz, m; } t[SIZE];
static const double dt = 0.01;
static void attract(int i) {
  struct body *b = &t[i];
  double vx = b->vx, vy = b->vy, vz = b->vz;
  for (int j = SIZE - 1; j >= 0; j--) if (i != j) {
    struct body *c = &t[j];
    double dx = b->x - c->x, dy = b->y - c->y, dz = b->z - c->z;
    double d = dx * dx + dy * dy + dz * dz, mag = dt / (d * sqrt(d));
    vx -= dx * c->m * mag; vy -= dy * c->m * mag; vz -= dz * c->m * mag;
  }
  b->vx = vx; b->vy = vy; b->vz = vz;
}
static double r(unsigned long i, unsigned long k) {
  return (double)(((i + 1) * 7919 + k * 104729) * (i + k + 3) % 100003) / 10000; }
static void program(void) {
  for (int i = 0; i < SIZE; i++)
    t[i] = (struct body){ r(i,0), r(i,1), r(i,2), r(i,3), r(i,4), r(i,5), r(i,6) };
  for (int n = 0; n < 20; n++) {
    parallel_for(SIZE, 16, attract);
    for (int i = 0; i < SIZE; i++) {
      struct body *b = &t[i]; b->x += dt * b->vx; b->y += dt * b->vy; b->z += dt * b->vz; }
  }
  double s = 0;
  for (int i = SIZE - 1; i >= 0; i--) {
    struct body *b = &t[i];
    s += b->x + b->y + b->z + b->m * (b->vx * b->vx + b->vy * b->vy + b->vz * b->vz); }
  printf("%a\n", s);
}
int main(void) { run_pool(program); }
