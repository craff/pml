// A queue made of two lists, as in the other versions: the back is reversed when the front is empty.
#include <stdio.h>
#include <stdlib.h>
typedef struct list { char a, b; struct list *next; } list;
typedef struct { list *front, *back; char last; } queue;
static list *cons(int a, int b, list *l) { list *r = malloc(sizeof(list)); *r = (list){ a, b, l }; return r; }
static queue push(queue q) { return (queue){ q.front, cons(!q.last, q.last, q.back), !q.last }; }
static queue pop(queue q) {
  if (q.front) {
    list x = *q.front; free(q.front);
    return (queue){ x.next, q.back, q.last ^ x.a };
  }
  list *l = 0;
  for (list *b = q.back; b; ) { list x = *b; free(b); l = cons(x.a, x.b, l); b = x.next; }
  if (!l) return (queue){ 0, 0, q.last };
  list x = *l; free(l);
  return (queue){ x.next, 0, q.last ^ x.b };
}
int main(void) {
  queue q = { 0, 0, 1 };
  for (int i = 0; i < 1 << 12; i++) q = push(q);
  for (int i = 0; i < 1 << 23; i++) q = pop(push(q));
  puts(q.last ? "true" : "false");
}
