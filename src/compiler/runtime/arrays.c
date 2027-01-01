/* {5 Arrays} */

typedef struct { val p; word n; } mixed;     /* value, or mark and integer */
#define MARK_OF(r) ((val)(-2 * (int64_t)(r) - 1))

static inline word header(val v) {
  word w = LOAD(&W(v));
  return w & 1 ? w : LOAD(&W(w));
}

/* The big arrays are allocated in the major heap: they are never copied, and the minor
   heaps keep the size of a cache. */
#define BIG 4096
API word pml_minor_size(word size) { return size < BIG ? size + 1 : 0; }

/* A block for an array of [size] words, in the memory [hp] if there is one and it is small.
   A major GC may be needed: it will start at the next allocation. */
static val array_block(val *hp, word size, word header) {
  if (hp && size < BIG) {
    hp[0] = (val)header;
    return hp + 1;
  }
  val t = major_alloc(size);
  __atomic_add_fetch(&major.used, size + 1, __ATOMIC_RELAXED);
  if (need_major()) __atomic_store_n(&self.limit, 0, __ATOMIC_RELAXED);
  __atomic_store_n(&W(t), header | major.color, __ATOMIC_RELEASE);
  return t;
}

/* Number of words for [n] elements, with a small number of bits. */
API word pml_array_size(word n, int64_t bits, int64_t start) {
  if (n >> 32) pml_abort("array too big");
  return start + (n * bits + 63) / 64;
}

/* Build an array where there is enough memory. The values are not initialised after a
   GC, so they must be. */
API val pml_new_array(val *hp, word size, word flags, word n, word first) {
  val *t = (val *)array_block(hp, size, size << 20 | flags | ARRAY | 1);
  t[0] = (val)n;
  if (START(flags) == 2) t[1] = (val)first;
  if (HAS_VALUES(flags)) memset(t + START(flags), 0, (size - START(flags)) * sizeof(val));
  return t;
}

static inline word read_raw(char *d, word i, int64_t r) {
  switch (r) {
  case 1: return ((uint8_t *)d)[i];
  case 2: return (int64_t)((int8_t *)d)[i];
  case 3: return ((uint16_t *)d)[i];
  case 4: return (int64_t)((int16_t *)d)[i];
  case 5: return ((uint32_t *)d)[i];
  case 6: return (int64_t)((int32_t *)d)[i];
  default: return ((word *)d)[i];
  }
}

static inline void write_raw(char *d, word i, int64_t bits, word n) {
  switch (bits) {
  case 8: ((uint8_t *)d)[i] = n; break;
  case 16: ((uint16_t *)d)[i] = n; break;
  case 32: ((uint32_t *)d)[i] = n; break;
  case 64: ((word *)d)[i] = n; break;
  default: {                               /* 1, 2 or 4 bits */
    int64_t s = (i * bits) & 7, m = ((1 << bits) - 1) << s;
    uint8_t *b = (uint8_t *)d + (i * bits >> 3);
    *b = (*b & ~m) | (n << s & m);
  }
  }
}

/* Representation of an element, from its mark. */
API int64_t pml_repr(val p) { return (int64_t)p < 0 ? (-1 - (int64_t)p) >> 1 : 0; }

/* The type of the indexes, in the header or as a mark. */
API int64_t pml_index(val t) { return INDEX(header(t)); }
API val pml_index_mark(val t) { return MARK_OF(INDEX(header(t))); }

/* The element number [i], for an array whose representation is not known. */
API mixed pml_get(val t, word i) {
  word w = header(t);
  int64_t r = REPR(w);
  val *d = F(t) + START(w);
  if (r == 0) return (mixed){ LOAD(d + i), 0 };
  if (r != BOXED) return (mixed){ MARK_OF(r), read_raw((char *)d, i, r) };
  val v = LOAD(d + i);
  if (IS_ATOMIC(v) || !v || !(header(v) & NUMBER)) return (mixed){ v, 0 };
  return (mixed){ MARK_OF((header(v) >> 32) + 1), ((word *)v)[0] };
}

/* Write a value in an array being built, that may be in the major heap. */
API void pml_put_value(val t, word i, val v) { write_field(resolve(t), i, v); }

API void pml_put_raw(val t, word start, word i, int64_t bits, word n) {
  write_raw((char *)(F(t) + start), i, bits, n);
}

API void pml_put_all(val t, word start, const char *data, word n) { memcpy(F(t) + start, data, n); }

/* The array must accept this element: see [pml_fit]. */
API void pml_put(val t, word i, val p, word n) {
  word w = header(t);
  int64_t r = REPR(w);
  if (r == 0 || r == BOXED) write_field(resolve(t), START(w) + i, p);
  else write_raw((char *)(F(t) + START(w)), i, REPR_BITS(r), n);
}

/* All the elements of a new array are the same. */
API void pml_fill(val t, word start, word nb, int64_t bits, word n) {
  char *d = (char *)(F(t) + start);
  if (!in_minor(t) && HAS_VALUES(W(t)))
    for (word i = 0; i < nb; i++) write_field(t, start + i, (val)n);
  else if (bits == 8) memset(d, n, nb);
  else if (bits < 8) {
    int64_t b = 0;
    for (int64_t i = 0; i < 8; i += bits) b |= n << i;
    memset(d, b, (nb * bits + 7) / 8);
  } else for (word i = 0; i < nb; i++) write_raw(d, i, bits, n);
}

API word pml_copy_size(val t) { return WSIZE(header(t)); }

API val pml_copy(val *hp, val t) {
  word w = header(t);
  val u = array_block(hp, WSIZE(w), w & ~(word)(MARK | COLOR));
  if (in_minor(u) || !HAS_VALUES(w)) memcpy(u, t, WSIZE(w) * sizeof(val));
  else {
    memcpy(u, t, START(w) * sizeof(val));
    memset(F(u) + START(w), 0, (WSIZE(w) - START(w)) * sizeof(val));
    for (word i = START(w); i < WSIZE(w); i++) write_field(u, i, LOAD(F(t) + i));
  }
  return u;
}

/* The first index of an array. */
static inline word first_index(val t) { return START(header(t)) == 2 ? ((word *)t)[1] : 0; }

/* Copy the elements of [t] between two indexes in the array [u]. */
static void copy_part(val u, val t, word lo, word hi, int64_t bits) {
  word w = header(t);
  char *d = (char *)(F(u) + START(W(u))), *s = (char *)(F(t) + START(w));
  word i = lo - first_index(u), j = lo - first_index(t), n = hi - lo + 1;
  if (HAS_VALUES(w))
    for (word k = 0; k < n; k++)
      write_field(u, START(W(u)) + i + k, LOAD(F(t) + START(w) + j + k));
  else if (bits >= 8) memcpy(d + i * bits / 8, s + j * bits / 8, n * bits / 8);
  else for (word k = 0; k < n; k++) {
    word a = (i + k) * bits, b = (j + k) * bits, m = (1 << bits) - 1;
    word e = (((uint8_t *)s)[b / 8] >> b % 8) & m;
    uint8_t *p = (uint8_t *)d + a / 8;
    *p = (*p & ~(m << a % 8)) | e << a % 8;
  }
}

static val new_part(val t, word lo, word hi, int64_t bits, int64_t start) {
  word n = hi - lo + 1;
  return pml_new_array(0, pml_array_size(n, bits, start), header(t) & 0xfff00, n, lo);
}

/* The array with the elements of the part [t], which has these bounds. There is no copy if
   [t] is a whole array. */
API val pml_whole(val t, word lo, word hi, int64_t bits, int64_t start) {
  word n = hi - lo + 1;
  if (((word *)t)[0] == n && (!n || first_index(t) == lo)) return t;
  val u = new_part(t, lo, hi, bits, start);
  copy_part(u, t, lo, hi, bits);
  return u;
}

/* The part from [lo] to [hi], with the elements of [t] before [m] and then the ones of [u].
   There is no copy if they are two parts of the same array. */
API val pml_join(val t, val u, word lo, word m, word hi, int64_t bits, int64_t start) {
  if (t == u) return t;
  val r = new_part(t, lo, hi, bits, start);
  copy_part(r, t, lo, m - 1, bits);
  copy_part(r, u, m, hi, bits);
  return r;
}

/* Memory to put the element [p] in the array [t]. An array usually has the same
   representation as its new elements. Otherwise its integers must be in blocks. */
API word pml_fit_size(val t, val p) {
  word w = header(t);
  int64_t r = REPR(w), q = pml_repr(p);
  if (LIKELY(r == q)) return 0;
  word n = ((word *)t)[0];
  word box = q ? 2 : 0;
  if (r == BOXED) return box;
  return box + 1 + START(w) + n + (r ? 2 * n : 0);
}

/* A number of the type [r]. */
static val box(val **hp, word n, int64_t r) {
  val *p = *hp;
  p[0] = (val)((word)(r - 1) << 32 | (word)1 << 18 | NUMBER | 1);
  p[1] = (val)n;
  *hp = p + 2;
  return p + 1;
}

/* The results are in [self]. */
API void pml_fit(val *hp, val t, val p, word n) {
  t = resolve(t);             /* a GC may have copied it */
  word w = header(t);
  int64_t r = REPR(w);
  if ((int64_t)p < 0) p = box(&hp, n, pml_repr(p));
  if (r != BOXED) {
    word nb = ((word *)t)[0], start = START(w);
    val *d = F(t) + start;
    val *u = hp + 1;
    hp += 1 + start + nb;
    u[-1] = (val)((start + nb) << 20 | INDEX(w) << 16 | (word)BOXED << 12 | (w & 512) | 256 | ARRAY
                  | 1);
    memcpy(u, t, start * sizeof(val));
    for (word i = 0; i < nb; i++)
      u[start + i] = r ? box(&hp, read_raw((char *)d, i, r), r) : LOAD(d + i);
    t = u;
  }
  self.array = t;
  self.element = p;
}
/* C can only read an array of numbers of the type [r]. */
API void pml_check_array(val t, int64_t r) {
  if (REPR(header(t)) != r) pml_abort("the elements of this array are not kept as in C.");
}

API val pml_fit_array(void) { return self.array; }
API val pml_fit_element(void) { return self.element; }
