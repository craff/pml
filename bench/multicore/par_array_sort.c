#include <stdio.h>
#include "pool.h"
typedef unsigned long u64;

// Merge the elements of a from i to m and from j to n in b.
static void merge(u64 *a, long i, long m, long j, long n, u64 *b) {
  while (i < m && j < n) *b++ = a[i] <= a[j] ? a[i++] : a[j++];
  while (i < m) *b++ = a[i++];
  while (j < n) *b++ = a[j++];
}
// First index from i to m where the element is not smaller than x, or greater if strict.
static long find(u64 *a, u64 x, long i, long m, int strict) {
  while (i < m) {
    long c = (i + m) / 2;
    if (a[c] < x || (strict && a[c] == x)) i = c + 1; else m = c;
  }
  return i;
}
typedef struct { task t; int d; u64 *a; long i, m, j, n; u64 *b; } merge_task;
static void par_merge(task *t) {
  merge_task *p = (merge_task *)t;
  long i = p->i, m = p->m, j = p->j, n = p->n, c, e;
  if (!p->d || m - i + n - j < 2) { merge(p->a, i, m, j, n, p->b); return; }
  if (m - i >= n - j) { c = (i + m) / 2; e = find(p->a, p->a[c], j, n, 0); }
  else { e = (j + n) / 2; c = find(p->a, p->a[e], i, m, 1); }
  merge_task x = { .d = p->d - 1, .a = p->a, .i = i, .m = c, .j = j, .n = e, .b = p->b };
  merge_task y = { .d = p->d - 1, .a = p->a, .i = c, .m = m, .j = e, .n = n,
                   .b = p->b + (c - i) + (e - j) };
  fork_task(&x.t, par_merge);
  par_merge(&y.t);
  join_task(&x.t);
}

// Sort the elements of a from i to j. The result is in b if to_b.
static void sort(u64 *a, u64 *b, long i, long j, int to_b) {
  if (j - i < 2) { if (to_b && i < j) b[i] = a[i]; return; }
  long m = (i + j) / 2;
  sort(a, b, i, m, !to_b);
  sort(a, b, m, j, !to_b);
  if (to_b) merge(a, i, m, m, j, b + i); else merge(b, i, m, m, j, a + i);
}
typedef struct { task t; int d; u64 *a, *b; long i, j; int to_b; } sort_task;
static void par_sort(task *t) {
  sort_task *p = (sort_task *)t;
  if (!p->d) { sort(p->a, p->b, p->i, p->j, p->to_b); return; }
  long m = (p->i + p->j) / 2;
  sort_task x = { .d = p->d - 1, .a = p->a, .b = p->b, .i = p->i, .j = m, .to_b = !p->to_b };
  sort_task y = x;
  y.i = m;
  y.j = p->j;
  fork_task(&x.t, par_sort);
  par_sort(&y.t);
  join_task(&x.t);
  merge_task r = { .d = p->d, .a = p->to_b ? p->a : p->b, .i = p->i, .m = m, .j = m, .n = p->j,
                   .b = (p->to_b ? p->b : p->a) + p->i };
  par_merge(&r.t);
}

static void print_digits(u64 n) {
  if (n) { print_digits(n / 2); printf("%lu", n % 2); }
}
static void program(void) {
  const long size = 4194304;
  u64 acc = 0;
  for (u64 n = 0; n < 3; n++) {
    u64 x = 1 + 1234 * n, *a = malloc(size * sizeof(u64)), *b = malloc(size * sizeof(u64));
    for (u64 i = 0; i < size; i++) a[i] = (i * i + x) * 7654321 % 4194301;
    sort_task p = { .d = 6, .a = a, .b = b, .j = size };
    par_sort(&p.t);
    for (long i = 0; i < size; i++) acc = (acc * 31 + a[i]) % 1099511627776;
    free(a);
    free(b);
  }
  print_digits(acc); puts("");
}
int main(void) { run_pool(program); }
