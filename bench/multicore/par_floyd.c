// The matrix changes in place: the row and the column k are not changed by the step k.
#include <stdio.h>
#include "pool.h"
#define SIZE 800
typedef unsigned long u64;
static u64 t[SIZE][SIZE];

static int k;
static void row(int i) {
  u64 *through = t[k], *r = t[i], d = r[k];
  if (i == k) return;
  for (int j = 0; j < SIZE; j++) {
    u64 y = d + through[j];
    if (y < r[j]) r[j] = y;
  }
}
static void print_digits(u64 n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
static void program(void) {
  for (u64 i = 0; i < SIZE; i++)
    for (u64 j = 0; j < SIZE; j++) {
      u64 x = (i * i * 7919 + j * 7907 + i * j) % 200;
      t[i][j] = i == j ? 0 : x < 100 ? x + 1 : 1000000;
    }
  for (k = SIZE - 1; k >= 0; k--) parallel_for(SIZE, 40, row);
  u64 acc = 0;
  for (int i = SIZE - 1; i >= 0; i--)
    for (int j = SIZE - 1; j >= 0; j--) acc = (acc * 31 + t[i][j]) % 1099511627776;
  print_digits(acc); puts("");
}
int main(void) { run_pool(program); }
