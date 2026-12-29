#include <stdio.h>
#include "pool.h"
#define SIZE 500
typedef unsigned long u64;
static u64 x[SIZE][SIZE], y[SIZE][SIZE], z[SIZE][SIZE];

static void make(u64 seed, u64 (*x)[SIZE]) {
  for (int i = 0; i < SIZE; i++)
    for (int j = 0; j < SIZE; j++) x[i][j] = (i * 31 + j) * seed % 101;
}
static void row(int i) {
  for (int j = 0; j < SIZE; j++) {
    u64 acc = 0;
    for (int k = 0; k < SIZE; k++) acc += x[i][k] * y[k][j];
    z[i][j] = acc;
  }
}
static void print_digits(u64 n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
static void program(void) {
  make(7, x);
  make(13, y);
  parallel_for(SIZE, 10, row);
  u64 acc = 0;
  for (int i = SIZE - 1; i >= 0; i--)
    for (int j = SIZE - 1; j >= 0; j--) acc = (acc * 31 + z[i][j]) % 1099511627776;
  print_digits(acc); puts("");
}
int main(void) { run_pool(program); }
