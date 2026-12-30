/* {5 Colors of the major heap} */

/* Is it a block of the major heap which is not visited yet in this cycle? */
static inline int is_white(val v) {
  if (IS_ATOMIC(v) || !v || in_minor(v)) return 0;
  word w = LOAD(&W(v));
  return (w & COLOR) != major.color && KIND(w) != STATIC;
}

/* Only the thread of the major GC, or the one that stopped the others, gives a color
   to a block. A lazy block can be changed by [forget] at the same time. */
static void mark(val v) {
  if (!is_white(v)) return;
  word w = LOAD(&W(v));
  if (KIND(w) == LAZY) while (!CAS(&W(v), &w, w ^ COLOR));
  else W(v) = w ^ COLOR;
  push(&major.todo, (word)v);
}

/* What was reachable at the beginning of the cycle must be visited: this is called
   before the program removes [v] from a block of the major heap. */
static void shade(val v) {
  if (LOAD(&major.phase) != MARKING || !is_white(v)) return;
  pthread_mutex_lock(&major.mutex);
  push(&major.shaded, (word)v);
  pthread_mutex_unlock(&major.mutex);
}

/* {5 Visit of the blocks} */

/* The blocks are small: this is faster than [memcpy], and the barrier prevents the compiler
   from calling it. */
static inline void copy_words(val c, val v, size_t n) {
  for (size_t i = 0; i < n; i++) {
    F(c)[i] = F(v)[i];
    __asm__("");
  }
}

/* New address of [v], in a collection of the heaps of [t]. The blocks of the active
   heap do not move, except those that a block of the major heap contains: [deep].
   Only the result of a lazy value of the major heap may be in a minor heap. */
static NOINLINE val visit_block(thread *t, val v, int deep) {
  if (!in_minor(v)) {
    if (gc.snapshot) mark(v);
    return v;
  }
  /* Another thread has written the result of a lazy value that has just been copied in
     the major heap. It is in its own list [grey], and its heap may be freed at any
     time. */
  if (t->horizon == NEVER && heap_of(v) / SLOTS != t->id) return v;
  word w = LOAD(&W(v));
  for (;;) {
    if (!(w & 1)) {
      if (gc.snapshot) mark((val)w);
      return (val)w;
    }
    if (!deep && t->keep && heap_of(v) == t->active) {
      if (w & MARK) return v;
      if (self.alone) W(v) = w | MARK;
      else if (!CAS(&W(v), &w, w | MARK)) continue;
      push(&self.todo, (word)v);
      return v;
    }
    size_t n = WSIZE(w);
    val c = major_alloc(n);
    W(c) = (w & ~(word)MARK) | major.color;
    if (KIND(w) == LAZY) {
      val s = STATE(v);       /* read before the result */
      memcpy(c, v, n * sizeof(val));
      F(c)[1] = s;
    } else copy_words(c, v, n);
    if (self.alone) W(v) = (word)c;
    else {
      if (!CAS(&W(v), &w, (word)c)) { major_free(c, n); continue; }
      if (KIND(w) == LAZY) { FENCE(); transfer(v, c); }
    }
    self.promoted += n + 1;
    push(&self.todo, (word)c);
    return c;
  }
}
static NOINLINE void strange(val v, void *from) {
  static int n; if (n++ < 20) fprintf(stderr, "STRANGE %p from %p minors %ld\n", v, from, self.minors);
}
static inline val visit(thread *t, val v, int deep) {
  if (!IS_ATOMIC(v) && v && !in_minor(v) && (word)v > (word)1 << 32) strange(v, __builtin_return_address(0));
  if (IS_ATOMIC(v) || !v || (!in_minor(v) && !gc.snapshot)) return v;
  return visit_block(t, v, deep);
}

/* LLVM gives a table with the return address of each call where a GC is possible, the
   size of the frame, and the position of the values from the stack pointer. There is a
   mask for each 64 words. */
extern char __LLVM_StackMaps[] __attribute__((weak));
typedef struct { word pc, size, nb; word *masks, mask; } site;
static struct { site *data; word max; } sites;

static inline site *find_site(word pc) {
  if (!pc) return 0;
  for (word i = pc * 0x9E3779B97F4A7C15 >> 32;; i++) {
    site *s = sites.data + (i & (sites.max - 1));
    if (s->pc == pc) return s;
    if (!s->pc) return 0;
  }
}

#if defined(__x86_64__)
#define SP 7
#define CALLER_SP() ((char *)__builtin_frame_address(0) + 16)
#define RETURN_SLOT(f, s) ((word *)((f).sp + (s)->size))
#elif defined(__aarch64__)
#define SP 31
#define CALLER_SP() ((char *)__builtin_sponentry())
#define RETURN_SLOT(f, s) ((word *)(f).fp + 1)
#endif

/* The format is described in https://llvm.org/docs/StackMaps.html. */
static void init_sites(void) {
  struct { uint8_t version, pad[3]; uint32_t funs, constants, records; } *h =
    (void *)__LLVM_StackMaps;
  sites.max = 1;
  if (!h) { sites.data = calloc(1, sizeof(site)); return; }
  if (h->version != 3) pml_abort("unknown version of the stack maps");
  while (sites.max < 2 * h->records + 1) sites.max *= 2;
  sites.data = calloc(sites.max, sizeof(site));
  word *fun = (word *)(h + 1);
  char *p = (char *)(fun + 3 * h->funs + h->constants);
#define ALIGN(p) ((char *)(((word)(p) + 7) & ~(word)7))
  for (uint32_t i = 0; i < h->funs; i++, fun += 3)
    for (word j = 0; j < fun[2]; j++) {
      site s = { .pc = fun[0] + *(uint32_t *)(p + 8), .size = fun[1] };
      int n = *(uint16_t *)(p + 14);
      struct { uint8_t kind, pad; uint16_t size, reg, pad2; int32_t pos; } *l =
        (void *)(p + 16);
      word max = 0;
      /* 3 constants, and then the position of the base of each value and its own one */
      for (int k = 4; k < n; k += 2) {
        if (l[k].kind != 3 || l[k].reg != SP || l[k].size != 8 || l[k].pos < 0)
          pml_abort("unexpected position in the stack maps");
        if (l[k].pos / 512u + 1 > max) max = l[k].pos / 512u + 1;
      }
      s.nb = max;
      if (max > 1) s.masks = calloc(max, sizeof(word));
      for (int k = 4; k < n; k += 2)
        *(max > 1 ? s.masks + l[k].pos / 512 : &s.mask) |=
          (word)1 << l[k].pos / 8 % 64;
      word k = s.pc * 0x9E3779B97F4A7C15 >> 32;
      while (sites.data[k & (sites.max - 1)].pc) k++;
      sites.data[k & (sites.max - 1)] = s;
      p = ALIGN(l + n);
      p = ALIGN(p + 4 + 4 * *(uint16_t *)(p + 2));
    }
}

/* The frame of the function that called the one of [f]. [d] is added to the addresses,
   to read the copy of a stack. */
static inline frame caller(frame f, site *s, ptrdiff_t d) {
  frame c = { *(word *)((char *)RETURN_SLOT(f, s) + d), 0, 0 };
#if defined(__x86_64__)
  c.sp = f.sp + s->size + 8;
#else
  c.sp = f.sp + s->size;
  c.fp = *(char **)(f.fp + d);
#endif
  return c;
}

/* Execute the code for all the addresses [x] of the values of a frame. */
#define VALUES_OF(s, sp, x, code)                                                      \
  for (word i_ = 0; i_ < (s)->nb; i_++)                                             \
    for (word m_ = (s)->nb > 1 ? (s)->masks[i_] : (s)->mask; m_; m_ &= m_ - 1) {    \
      val *x = (val *)(sp) + 64 * i_ + __builtin_ctzl(m_);                          \
      code;                                                                         \
    }

/* The collections do not visit again the frames that did not run since
   [gc.nb] of them, because their values are in the major heap. The stack pointer of a
   frame is at least [fib->seen_sp] if it did not run since the last collection, and
   [fib->old_sp] if it did not have to be visited. To know it, the return address to the
   first frame after [fib->seen_sp] is replaced by [pml_stub], which moves the limit. The
   real one is in [fib->real], or 0. The position of this address may change in a tail
   call. */
#define NOWHERE ((char *)~(word)0)
extern char pml_stub[];

/* Where the return address is replaced. */
static word *stub_slot(fiber *fib) {
  if (!fib->real) return 0;
  frame f = fib->last_frame;
  for (;;) {
    site *s = find_site(f.pc);
    if (!s) pml_abort("the limit of the frames is lost");
    if (*RETURN_SLOT(f, s) == (word)pml_stub) return RETURN_SLOT(f, s);
    f = caller(f, s, 0);
  }
}

static void remove_stub(fiber *fib) {
  word *slot = stub_slot(fib);
  if (slot) *slot = fib->real;
  fib->real = 0;
}

/* All the frames must be visited. */
static void forget_frames(fiber *fib) {
  remove_stub(fib);
  fib->seen_sp = fib->old_sp = NOWHERE;
}

/* Put the limit at the frame that called the one of [f]. */
static void set_limit(fiber *fib, frame f, site *s) {
  frame c = caller(f, s, 0);
  if (!find_site(c.pc)) { fib->seen_sp = fib->old_sp = NOWHERE; return; }
  fib->real = c.pc;
  *RETURN_SLOT(f, s) = (word)pml_stub;
  fib->seen_sp = c.sp;
  fib->seen_fp = c.fp;
  if (fib->old_sp < fib->seen_sp) fib->old_sp = fib->seen_sp;
}

/* The program returns to the frame of the limit. The result is its address. */
__attribute__((used)) word pml_move_limit(void) {
  fiber *fib = self.run;
  word pc = fib->real;
  frame f = { pc, fib->seen_sp, fib->seen_fp };
  fib->real = 0;
  for (int i = 0; i < fib->stride; i++) {
    frame c = caller(f, find_site(f.pc), 0);
    if (!find_site(c.pc)) break;
    f = c;
  }
  if (fib->stride < 256) fib->stride = 2 * fib->stride + 1;
  set_limit(fib, f, find_site(f.pc));
  return pc;
}

/* It keeps the registers that contain the result of a function: at most three addresses, and
   four integers in the registers of the floating point numbers. */
#if defined(__x86_64__)
__asm__(".text\n.globl pml_stub\npml_stub:\n"
        "push %rbp\nmov %rsp, %rbp\nsub $64, %rsp\nand $-16, %rsp\n"
        "mov %rax, -8(%rbp)\nmov %rdx, -16(%rbp)\nmov %rcx, -24(%rbp)\n"
        "movsd %xmm0, -32(%rbp)\nmovsd %xmm1, -40(%rbp)\n"
        "movsd %xmm2, -48(%rbp)\nmovsd %xmm3, -56(%rbp)\n"
        "call pml_move_limit\nmov %rax, %r11\n"
        "mov -8(%rbp), %rax\nmov -16(%rbp), %rdx\nmov -24(%rbp), %rcx\n"
        "movsd -32(%rbp), %xmm0\nmovsd -40(%rbp), %xmm1\n"
        "movsd -48(%rbp), %xmm2\nmovsd -56(%rbp), %xmm3\nmov %rbp, %rsp\npop %rbp\n"
        "jmp *%r11\n");
#else
__asm__(".text\n.globl pml_stub\npml_stub:\n"
        "stp x0, x1, [sp, #-64]!\nstr x2, [sp, #16]\nstp d0, d1, [sp, #32]\n"
        "stp d2, d3, [sp, #48]\nbl pml_move_limit\nmov x16, x0\n"
        "ldp d2, d3, [sp, #48]\nldp d0, d1, [sp, #32]\nldr x2, [sp, #16]\n"
        "ldp x0, x1, [sp], #64\nbr x16\n");
#endif

static void visit_stack(thread *t, fiber *fib) {
  frame f = fib->last_frame;
  site *s, *last = find_site(f.pc);
  char *end = gc.snapshot ? NOWHERE : fib->old_sp;
  SET(&fib->root, visit(t, fib->root, 0));
  if (!last) return;
  remove_stub(fib);
  while (f.sp < end && (s = find_site(f.pc))) {
    VALUES_OF(s, f.sp, x, *x = visit(t, *x, 0));
    f = caller(f, s, 0);
  }
  fib->old_sp = t->keep ? fib->seen_sp : 0;
  fib->stride = 0;
  set_limit(fib, fib->last_frame, last);
}

/* All the frames of the copy of a continuation are visited: another thread may have
   been changing them during the copy. */
static void visit_cont(thread *t, cont *k, int copy) {
  frame f = k->last_frame;
  ptrdiff_t d = k->data - k->top;
  for (site *s; f.sp < k->base && (s = find_site(f.pc)); f = caller(f, s, d))
    VALUES_OF(s, f.sp + d, x, *x = visit(t, *x, copy));
}

static void mark_cont(cont *k) {
  frame f = k->last_frame;
  ptrdiff_t d = k->data - k->top;
  for (site *s; f.sp < k->base && (s = find_site(f.pc)); f = caller(f, s, d))
    VALUES_OF(s, f.sp + d, x, mark(*x));
}

/* Visit what the blocks contain. */
static inline void visit_field(thread *t, val v, word w, size_t i, int minor, int deep) {
  int result = KIND(w) == LAZY && i == 2;
  val x = LOAD(F(v) + i);
  val y = visit(t, x, deep || !(minor || result));
  if (x != y) SET(F(v) + i, y);
  if (result && !minor && !IS_ATOMIC(y) && y && in_minor(y)) push(&t->grey, (word)v);
}

static void visit_blocks(thread *t, int deep) {
  while (self.todo.nb) {
    val v = (val)self.todo.data[--self.todo.nb];
    word w = LOAD(&W(v));
    if (!(w & 1)) w = LOAD(&W(w)); /* another thread has copied it */
    int minor = in_minor(v);
    self.seen += WSIZE(w) + 1;
    if (KIND(w) == VALUES && !MASK(w)) {  /* most of the blocks */
      for (size_t i = 0; i < NB_VALUES(w); i++) {
        val x = LOAD(F(v) + i), y = visit(t, x, deep || !minor);
        if (x != y) SET(F(v) + i, y);
      }
      continue;
    }
    if (KIND(w) == CONT) {
      visit_cont(t, v, !minor);
      continue;
    }
    if (KIND(w) == ARRAY) {
      if (HAS_VALUES(w))
        for (size_t i = START(w); i < WSIZE(w); i++) visit_field(t, v, w, i, minor, deep);
      continue;
    }
    for (size_t i = FIRST(w); i < LAST(w); i++) visit_field(t, v, w, i, minor, deep);
    size_t i = LAST(w);
    for (word m = MASK(w); m; m >>= 1, i++)
      if (m & 1) visit_field(t, v, w, i, minor, deep);
  }
}
