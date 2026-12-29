#include <stdio.h>
#include "pool.h"
#define SIZE 1024
typedef unsigned long u64;
static u64 dead[SIZE], board[2][SIZE][SIZE];

static u64 three(u64 *r, int j) {
  return (j ? r[j - 1] : 0) + r[j] + (j < SIZE - 1 ? r[j + 1] : 0);
}
static int now;
static void row(int i) {
  u64 (*x)[SIZE] = board[now], (*y)[SIZE] = board[1 - now];
  u64 *above = i ? x[i - 1] : dead, *r = x[i], *below = i < SIZE - 1 ? x[i + 1] : dead;
  for (int j = 0; j < SIZE; j++) {
    u64 n = three(above, j) + three(r, j) + three(below, j);
    y[i][j] = n == 3 ? 1 : n == 4 ? r[j] : 0;
  }
}
static void print_digits(u64 n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
static void program(void) {
  for (u64 i = 0; i < SIZE; i++)
    for (u64 j = 0; j < SIZE; j++) board[0][i][j] = (i * i * 7 + j * j * 3 + i * j) % 11 <= 3;
  for (int n = 0; n < 100; n++) { parallel_for(SIZE, 16, row); now = 1 - now; }
  u64 acc = 0;
  for (int i = SIZE - 1; i >= 0; i--)
    for (int j = SIZE - 1; j >= 0; j--) acc = (acc * 31 + board[0][i][j]) % 1099511627776;
  print_digits(acc); puts("");
}
int main(void) { run_pool(program); }
