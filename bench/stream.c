// Streams of booleans: a cell keeps the function that computes it until it is needed. The cells that are read are
// freed.
#include <stdio.h>
#include <stdlib.h>
typedef struct stream {
  void (*compute)(struct stream *);   // null when the cell is known
  int hd;
  struct stream *tl;                  // or the stream that is needed to compute the cell
  int (*f)(int);
} stream;
static stream *new_stream(stream s) { stream *r = malloc(sizeof(stream)); *r = s; return r; }
static void force(stream *s) { if (s->compute) { s->compute(s); s->compute = 0; } }
static int not(int b) { return !b; }
static void compute_map(stream *s) {
  stream *t = s->tl;
  force(t);
  s->hd = s->f(t->hd);
  s->tl = new_stream((stream){ .compute = compute_map, .tl = t->tl, .f = s->f });
  free(t);
}
static stream *map(int (*f)(int), stream *s) { return new_stream((stream){ .compute = compute_map, .tl = s, .f = f }); }
static void compute_alt(stream *s) { s->tl = new_stream((stream){ .compute = compute_alt, .hd = !s->hd }); }

typedef struct { stream *s; int acc; } state;
static state step(state x) {
  stream *s = x.s;
  force(s);
  state r = { s->tl, x.acc ^ s->hd };
  free(s);
  return r;
}
static state pow2(int n, state (*f)(state), state x) { return n ? pow2(n - 1, f, pow2(n - 1, f, x)) : f(x); }
int main(void) {
  stream *alt = new_stream((stream){ .compute = compute_alt, .hd = 1 });
  state x = pow2(23, step, (state){ map(not, map(not, alt)), 1 });
  puts(x.acc ? "true" : "false");
}
