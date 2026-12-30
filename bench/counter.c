// Lists of booleans: the cells that change are allocated again.
#include <stdio.h>
#include <stdlib.h>
typedef struct list { char b; struct list *next; } list;
static list *cons(int b, list *l) { list *r = malloc(sizeof(list)); *r = (list){ b, l }; return r; }
static list *incr(list *l) {
  if (!l) return cons(1, 0);
  list c = *l; free(l);
  return c.b ? cons(0, incr(c.next)) : cons(1, c.next);
}
int main(void) {
  list *l = 0;
  for (int i = 0; i < 1 << 23; i++) l = incr(l);
  for (; l; l = l->next) putchar(l->b ? '1' : '0');
  puts("");
}
