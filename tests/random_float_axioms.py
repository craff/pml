#!/usr/bin/env python3
"""Compare the axioms of lib/float64_exact.pml and lib/float32_exact.pml with the processor, and with
the interpreter: a PML program prints the results, and the axioms are verified here with exact integers.

Usage: tests/random_float_axioms.py SEED NUMBER, from the root of the repository, after dune build."""
import os, random, subprocess, sys

PML = '_build/default/src/pml.exe'
FORMATS = {64: (53, 2045), 32: (24, 253)}      # bits of the mantissa, largest exponent

class Failed(Exception): pass
def check(b, what):
  if not b: raise Failed(what)

def make(n, neg, m, e):                        # the bits of m * 2^e
  p = FORMATS[n][0]
  while m < 1 << (p-1) and e > 0: m, e = 2 * m, e - 1
  return (neg << (n-1)) | (m if e == 0 else m + (e << (p-1)))

def number(r, n):                              # sign, mantissa and exponent
  p, last = FORMATS[n]; top = (1 << p) - 1
  m = r.choice([0, 1, 2, 3, top, top - 1, 1 << (p-1), (1 << (p-1)) + 1, r.randrange(top + 1),
                r.randrange(top + 1), r.randrange(1 << r.randrange(1, p))])
  e = r.choice([0, 0, 1, 2, last, last - 1, r.randrange(last + 1), last // 2 + r.randrange(-60, 60)])
  return (r.randrange(2), m, e)

def pair(r, n):
  p, last = FORMATS[n]; unit = 1074 if n == 64 else 149
  if r.random() < .4:                          # the product or the quotient is close to one of the bounds
    x = number(r, n); e = min(last, max(0, r.choice([unit, unit + last]) - x[2] + r.randrange(-p - 60, 3)))
    y = (r.randrange(2), number(r, n)[1], e if r.random() < .5 else min(last, max(0, x[2] + unit - e)))
    return x, y
  x = number(r, n); y = number(r, n)
  if r.random() < .8:                          # close exponents
    y = (y[0], y[1], min(last, max(0, x[2] + r.randrange(-p - 3, p + 4))))
  if r.random() < .1:                          # the sum is close to the overflow
    s = r.randrange(2)
    return (s, (1 << p) - r.randrange(1, 3), last), (s, (1 << (p-1)) + r.randrange(-2, 3), last - p + r.randrange(-1, 2))
  if r.random() < .3:                          # the sum is close to the middle of two numbers
    k = r.randrange(1, p)
    if x[2] >= k: y = (y[0], min((1 << p) - 1, (1 << (k-1)) + r.choice([0, 0, 1, -1])), x[2] - k)
  return x, y

def nearest(n, s, t, d=1):
  """Is no number of the format closer to t / d than s? It is enough to look at the ones around s."""
  p, last = FORMATS[n]; top = (1 << p) - 1
  def is_number(z):
    z = abs(z)
    e = max(0, z.bit_length() - p)
    return z & ((1 << e) - 1) == 0 and e <= last
  check(is_number(s), 'the result is not in the format')
  e = max(0, abs(s).bit_length() - p)
  return all(abs(s * d - t) <= abs(z * d - t)
             for g in (1 << e, 1 << max(0, e-1)) for z in (s - g, s + g) if is_number(z))

HEAD = '''include lib.bool
include lib.float64
include lib.float32
include lib.uint32
include lib.float64_parts
include lib.float32_parts
include lib.float64_sum
include lib.float32_sum
include lib.uint64
include lib.uint64_rec
val digit : uint64 ⇒ {} = fun d {
  ''' + ' else '.join(f'{{ if d =? {i}u64 {{ print "{i}" }}' for i in range(10))[2:] + ' else { {} }' + ' }' * 9 + '''
}
val rec digits : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ {} = fun d n {
  case d { 0u64 → {}
         | p + 1u64 → digits p (n / 10u64); digit (n % 10u64) } }
val word : uint64 ⇒ {} = fun n { digits (sized 20u64) n; print " " }
val boolean : bool ⇒ {} = fun b { word (if b { 1u64 } else { 0u64 }) }
'''
def functions(n):
  s = '' if n == 64 else '₃₂'
  f = f'f{n}_'; bits = 'f64_to_bits x' if n == 64 else 'u32_to_u64 (f32_to_bits x)'
  return f'''
val out{n} : float{n} ⇒ {{}} = fun x {{ let p = {f}parts x;
  word ({bits}); boolean ({f}finite x); boolean p.negative; word p.mantissa; word p.exponent }}
val examine{n} : bool ⇒ uint64 ⇒ uint64 ⇒ bool ⇒ uint64 ⇒ uint64 ⇒ {{}} = fun a m e b n f {{
  let x = {f}make a m e; let y = {f}make b n f;
  out{n} x; out{n} y; out{n} (x +ᶠ{s} y); out{n} (x -ᶠ{s} y); out{n} (x +ᶠ{s} {f}opp y); out{n} ({f}opp x);
  boolean (x ≤ᶠ{s} y); boolean (x <ᶠ{s} y); boolean (x =?ᶠ{s} y);
  out{n} (x +ᶠ{s} y -ᶠ{s} x); out{n} ({f}two_sum x y).error; out{n} ({f}fast_two_sum x y).error;
  let z = if x ≤ᶠ{s} y {{ {f}infinity }} else {{ if x =?ᶠ{s} {f}opp x {{ {f}opp {f}infinity }} else {{ {f}nan }} }};
  out{n} (x *ᶠ{s} y); out{n} (x /ᶠ{s} y);
  boolean ({f}finite z); boolean ({f}finite (x +ᶠ{s} z)); boolean ({f}finite (z +ᶠ{s} y)); boolean ({f}finite ({f}opp z));
  boolean ({f}finite (x *ᶠ{s} z)); boolean ({f}finite (z *ᶠ{s} y)); boolean ({f}finite (z /ᶠ{s} y)); print "\\n" }}
'''

def verify(n, x, y, words):
  p, last = FORMATS[n]
  def number():
    bits, finite, neg, m, e = (words.pop(0) for _ in range(5))
    check(m < 1 << p, 'f_mantissa')
    check(finite == (e <= last), 'finite')
    return bits, finite, (-1) ** neg * m * 2 ** e
  for v in (x, y):
    bits, finite, value = number()
    check(bits == make(n, *v), 'the bits of f_make')
    check(finite, 'f_make_finite'); check(value == (-1) ** v[0] * v[1] * 2 ** v[2], 'f_make_value')
  vx, vy = ((-1) ** v[0] * v[1] * 2 ** v[2] for v in (x, y))
  _, finite, s = number(); finite_sum = finite
  if finite: check(nearest(n, s, vx + vy), 'f_add_nearest')
  check(finite == (2 * abs(vx + vy) < ((2 << p) - 1) << last), 'f_add_overflow')
  sub, add = number(), number()
  check(sub == add, 'f_sub_opp')
  _, finite, o = number()
  check(finite, 'f_opp_finite'); check(o == -vx, 'f_opp_value')
  le, lt, eq = (words.pop(0) for _ in range(3))
  v, two, fast = number(), number(), number()
  # these are theorems: this tests the compiled programs
  if finite_sum and v[1]: check(two[1] and two[2] == vx + vy - s, 'f_two_sum_exact')
  if finite_sum and abs(vx) >= abs(vy): check(fast[1] and fast[2] == vx + vy - s, 'f_fast_two_sum_exact')
  unit = 1 << (1074 if n == 64 else 149); limit = ((2 << p) - 1) << last
  product, quotient = number(), number()
  for (_, finite, r), t, d, name in ((product, vx * vy, unit, 'mul'), (quotient, vx * unit, vy, 'div')):
    check(finite == (2 * abs(t) < limit * abs(d)), f'f_{name}_overflow')
    if finite: check(nearest(n, r, t, d), f'f_{name}_nearest')
  check(words == [0] * 7, 'an operand is not finite')
  check(le == (vx <= vy), 'f_leq_value'); check(lt == (vx < vy), 'f_lt_leq'); check(eq == (vx == vy), 'f_eq_leq')

def main():
  r = random.Random(int(sys.argv[1])); count = int(sys.argv[2]); f = f'bench/axioms{sys.argv[1]}'
  l = [(n, *pair(r, n)) for n in (r.choice([32, 64]) for _ in range(count))]
  arg = lambda v: f'{["false", "true"][v[0]]} {v[1]}u64 {v[2]}u64'
  with open(f + '.pml', 'w') as ch:
    ch.write(HEAD + functions(64) + functions(32))
    for i, (n, x, y) in enumerate(l): ch.write(f'val main{i} : {{}} = examine{n} {arg(x)} {arg(y)}\n')
  bad = 0
  def look(name, out):
    nonlocal bad
    lines = [s for s in out.split('\n') if s and s[0].isdigit()]
    if len(lines) != count: print(f'{name}: {len(lines)} results instead of {count}'); bad += 1; return
    for (n, x, y), s in zip(l, lines):
      try: verify(n, x, y, [int(w) for w in s.split()])
      except Failed as e: print(f'{name}: float{n} {x} {y}: {e}'); bad += 1
  look('interpreter', subprocess.run([PML, '--quiet', '--recompile', f + '.pml'], capture_output=True, text=True).stdout)
  c = subprocess.run([PML, '--quiet', '--constants', '0', '-c', f + '.pml', '-o', f + '.exe'], capture_output=True, text=True)
  if c.returncode: sys.exit((c.stdout + c.stderr)[-600:])
  look('compiled', subprocess.run([f + '.exe'], capture_output=True, text=True).stdout)
  for e in ('.pml', '.exe', '.mem', '.pmi'):
    if not bad and os.path.exists(f + e): os.remove(f + e)
  print(f'{count} cases, {bad} errors'); sys.exit(bad > 0)
main()
