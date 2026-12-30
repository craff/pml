#!/usr/bin/env python3
"""Compare lib/float_string.pml with exact computations in Python.

Usage: tests/random_float_strings.py SEED NUMBER, from the root of the repository, after dune
build."""
import math, os, random, struct, subprocess, sys
from fractions import Fraction
PML = '_build/default/src/pml.exe'
r = random.Random(int(sys.argv[1])); count = int(sys.argv[2]); f = f'bench/fstring{sys.argv[1]}'
MANT, EXPO = {64: 52, 32: 23}, {64: 11, 32: 8}

def value(n, b):
  """Exact value of a finite positive number."""
  m, e = b % 2 ** MANT[n], b >> MANT[n]
  bias = 2 ** (EXPO[n]-1) - 1 + MANT[n]
  return Fraction(m + (2 ** MANT[n] if e else 0)) * Fraction(2) ** (max(e, 1) - bias)
def nearest(n, x):
  """Bits of the nearest number, by dichotomy."""
  inf = (2 ** EXPO[n] - 1) << MANT[n]
  lo, hi = 0, inf
  while hi - lo > 1:
    mid = (lo + hi) // 2
    if value(n, mid) <= x: lo = mid
    else: hi = mid
  a = value(n, lo); b = value(n, hi) if hi < inf else 2 * a - value(n, lo - 1)
  if x == a: return lo
  if x - a != b - x: return lo if x - a < b - x else hi
  return lo if lo % 2 == 0 else hi

def shortest(n, b):
  x = value(n, b)
  for d in range(1, 18):
    # the closest number with d digits
    e = math.floor(math.log10(x)) if x > Fraction(1, 10 ** 300) else len(str(x.numerator)) - len(str(x.denominator))
    while Fraction(10) ** e > x: e -= 1
    while Fraction(10) ** (e+1) <= x: e += 1
    unit = Fraction(10) ** (e - d + 1); q = x // unit
    good = [c for c in (q, q + 1) if nearest(n, c * unit) == b]
    if good:
      c = min(good, key=lambda c: (abs(c * unit - x), c % 2)); s = str(c); k = e + 1 + len(s) - d
      return s.rstrip('0'), k
def decimal(n, b):
  if b == 0: return '0.0'
  s, k = shortest(n, b)
  if 0 < k <= 16: return (s[:k] + '0' * (k - len(s))) + '.' + (s[k:] or '0')
  if -4 < k <= 0: return '0.' + '0' * -k + s
  return s[0] + ('.' + s[1:] if s[1:] else '') + 'e%+03d' % (k - 1)
def hexa(n, b):
  m, e = b % 2 ** MANT[n], b >> MANT[n]
  h = '%x' % (m << (-MANT[n] % 4)); h = h.rjust((MANT[n] + 3) // 4, '0').rstrip('0')
  e2 = 0 if b == 0 else max(e, 1) - (2 ** (EXPO[n]-1) - 1)
  return ('0x1' if e else '0x0') + ('.' + h if h else '') + 'p%+d' % e2
def text(g, n, b):
  s, a = b >> (n-1), b % 2 ** (n-1); inf = (2 ** EXPO[n] - 1) << MANT[n]
  if a > inf: return 'nan'
  return '-' * s + ('inf' if a == inf else g(n, a))

def number(n):
  c = r.randrange(6)
  if c == 0: b = r.choice([0, 1, 2, 2 ** MANT[n] - 1, 2 ** MANT[n], ((2 ** EXPO[n] - 1) << MANT[n]) + r.choice([-1, 0, 1])])
  elif c == 1: b = r.randrange(1, 2 ** EXPO[n] - 1) << MANT[n]      # powers of 2
  elif c == 2: b = nearest(n, Fraction(r.randrange(1, 10 ** r.randrange(1, 9)), 10 ** r.randrange(0, 12)))
  elif c == 3: b = nearest(n, Fraction(r.randrange(1, 10 ** r.randrange(1, 20))))
  else: b = r.randrange(2 ** (n-1))
  return b | (r.randrange(2) << (n-1))
def exact_text(x):
  k = 0
  while x.denominator != 1: x *= 10; k += 1
  s = str(x.numerator).rjust(k + 1, '0')
  return s[:len(s)-k] + '.' + s[len(s)-k:]

lines, ref = [], []
def add(e, out): lines.append(f'val test{len(lines)} : {{}} = {e}; print "\\n"'); ref.append(out)
for _ in range(count):
  n = r.choice([64, 32]); b = number(n)
  c = r.randrange(5)
  if c == 0: add(f'print_str (f{n}_to_string (f{n}_of_bits {b}u{n}))', text(decimal, n, b))
  elif c == 1: add(f'print_str (f{n}_to_hexa (f{n}_of_bits {b}u{n}))', text(hexa, n, b))
  else:
    inf = (2 ** EXPO[n] - 1) << MANT[n]; a = b % 2 ** (n-1); sign = r.choice(['', '-', '+']); res = None
    if a >= inf: a = 1
    if c == 2:                                # an exact number, or the middle of two of them
      x = value(n, a) if r.random() < .3 else (value(n, a) + value(n, a+1) if a + 1 < inf else 2 * value(n, a)) / 2
      s = exact_text(x)
      if r.random() < .5: s += r.choice(['0', '1', '00000000000000000000001'])
    elif c == 3:
      x = Fraction(r.randrange(10 ** r.randrange(1, 25)))
      e = r.choice([0, r.randrange(-30, 30), r.randrange(-400, 400)]); s = str(x); i = r.randrange(len(s) + 1)
      s = s[:i] + r.choice(['.', '.' if i == len(s) else '.']) + s[i:] + f'{r.choice("eE")}{e}'
      if r.random() < .2: s = r.choice(['', '.', 'e5', '1e', '1.2.3', 'x', '1e+', '12a', '0x', '0xp3', '--1', '1 ', 'inf', 'NaN', '1e999999999999', '0e99999', '1e-99999999'])
    else:
      i = r.randrange(1, 2 ** r.randrange(1, 100)); d = '%x' % i; j = r.randrange(len(d) + 1)
      s = '0x' + d[:j] + '.' + d[j:] + 'p%+d' % r.choice([0, r.randrange(-80, 80), r.randrange(-1200, 1100)])
    t = s.lower()
    try:
      if t in ('inf', 'nan'): v = inf if t == 'inf' else inf + 2 ** (MANT[n]-1)
      elif t.startswith('0x'):
        m, e = t[2:].split('p'); p, q = m.split('.'); assert p + q
        v = nearest(n, Fraction(int(p + q, 16), 16 ** len(q)) * Fraction(2) ** int(e))
      else:
        m, _, e = t.partition('e'); assert ('e' in t) == (e != '')
        assert set(m) <= set('0123456789.') and m.count('.') < 2 and m.strip('.')
        assert e == '' or (e.lstrip('+-').isdigit() and len(e) - len(e.lstrip('+-')) < 2)
        p, _, q = m.partition('.'); x = Fraction(int(p + q), 10 ** len(q)); e = int(e or 0)
        v = 0 if x == 0 or e < -2000 else inf if e > 2000 else nearest(n, x * Fraction(10) ** e)
      v |= (sign == '-') << (n-1)
      if t == 'nan': v = inf + 2 ** (MANT[n]-1)
      res = str(v)
    except (AssertionError, ValueError): res = 'None'
    add(f'show{n} (f{n}_of_string "{sign + s}")', res)
HEAD = '''include lib.option
include lib.list
include lib.uint64
include lib.uint32
include lib.uint64_rec
include lib.string
include lib.string_print
include lib.float64
include lib.float32
include lib.float_string
val show_bits : uint64 ⇒ {} = fun n { print_str (of_chars (decimal_from (sized 20u64) n [])) }
val show64 : option⟨float64⟩ ⇒ {} = fun o {
  case o { None → print "None" | Some[x] → show_bits (f64_to_bits x) } }
val show32 : option⟨float32⟩ ⇒ {} = fun o {
  case o { None → print "None" | Some[x] → show_bits (u32_to_bits64 (f32_to_bits x)) } }
'''
with open(f + '.pml', 'w') as ch: ch.write(HEAD + '\n'.join(lines) + '\n')
bad = 0
def look(name, out):
  global bad
  l = out.split('\n')[-len(ref)-1:-1]
  if len(l) != len(ref): print(name, 'failed:', out[-1000:]); bad += 1
  for e, a, b in zip(lines, l, ref):
    if a != b: bad += 1; print(name, 'WRONG', e[:400], '\n  gives', a, '\n  not  ', b)
def run(cmd): return subprocess.run(cmd, capture_output=True, text=True)
if count <= 300: look('interpreter', run([PML, '--quiet', '--recompile', f + '.pml']).stdout)
for opt in (['--constants', '0', '-O0'], ['--constants', '0', '-O3']):
  p = run([PML, '--quiet'] + opt + ['-c', f + '.pml', '-o', f + '.exe'])
  if p.returncode: print(opt, (p.stdout + p.stderr)[-1000:]); bad += 1
  else: look(' '.join(opt), run([f + '.exe']).stdout)
for e in ('.pml', '.exe', '.pmi', '.mem'):
  if os.path.exists(f + e) and not bad: os.remove(f + e)
print(count, 'conversions,', bad, 'errors'); sys.exit(bad > 0)
