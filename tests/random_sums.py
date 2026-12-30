#!/usr/bin/env python3
"""Compare the two sums of lib/float64_sums.pml and the dot product of lib/float64_products.pml, and the
same for float32, with the exact results: the proved bounds must hold for the compiled programs. Many
of the sums are almost 0.

Usage: tests/random_sums.py SEED NUMBER, from the root of the repository, after dune build."""
import os, random, subprocess, sys
from fractions import Fraction

PML = '_build/default/src/pml.exe'
BITS = {64: 53, 32: 24}

def numbers(r, n):
  p = BITS[n]; span = r.choice([1, 10, p, 2 * p])
  one = lambda: Fraction(r.randrange(-(1 << p) + 1, 1 << p)) * Fraction(2) ** (r.randrange(-span, span + 1) - p)
  l = [one() for _ in range(r.randrange(1, 40))]
  if r.random() < .7:                          # terms that cancel the other ones
    l += [-x for x in l]; r.shuffle(l); l += [one() * Fraction(2) ** -span for _ in range(r.randrange(3))]
  return l

def literal(n, x):
  m, e = x.numerator, 0
  while x.denominator >> e > 1: e += 1
  while abs(m) >= 1 << BITS[n]: m //= 2; e -= 1
  return ('-' if m < 0 else '') + f'0x{abs(m):x}p{-e}f{n}'

def main():
  r = random.Random(int(sys.argv[1])); count = int(sys.argv[2]); f = f'bench/sums{sys.argv[1]}'
  l = [(n, numbers(r, n)) for n in (r.choice([32, 64]) for _ in range(count))]
  with open(f + '.pml', 'w') as ch:
    ch.write('''include lib.bool
include lib.uint64
include lib.uint64_order
include lib.vector
include lib.array
include lib.list
include lib.float64
include lib.float32
include lib.float_string
include lib.string_print
include lib.float64_sums
include lib.float32_sums
include lib.float64_products
include lib.float32_products
''')
    for i, (n, xs) in enumerate(l):
      t = ' else { '.join(f'if i =? {j}u64 {{ {literal(n, x)} }}' for j, x in enumerate(xs[:-1]))
      t = t + f' else {{ {literal(n, xs[-1])} ' + '}' * (len(xs) - 1) if len(xs) > 1 else literal(n, xs[0])
      ch.write(f'val x{i} : uint64 ⇒ float{n} = fun i {{ {t} }}\n')
      for s in ('sum', 'sum2', 'dot'):
        v = f'f{n}_{s} {len(xs)-1}u64 x{i}' + (f' (fun j {{ x{i} ({len(xs)-1}u64 - j) }})' if s == 'dot' else '')
        v = v if n == 64 else f'f32_to_f64 ({v})'
        ch.write(f'val r{i}_{s} : {{}} = print_str (f64_to_hexa ({v})); print "\\n"\n')
  c = subprocess.run([PML, '--quiet', '--constants', '0', '-c', f + '.pml', '-o', f + '.exe'], capture_output=True, text=True)
  if c.returncode: sys.exit((c.stdout + c.stderr)[-900:])
  out = [Fraction(float.fromhex(s)) for s in subprocess.run([f + '.exe'], capture_output=True, text=True).stdout.split()]
  if len(out) != 3 * count: sys.exit(f'{len(out)} results')
  bad = 0; worst = [Fraction(0)] * 3
  for i, (n, xs) in enumerate(l):
    u = Fraction(1, 1 << BITS[n]); m = len(xs); t = sum(xs); a = sum(map(abs, xs))
    e1, e2 = abs(out[3*i] - t), abs(out[3*i+1] - t)
    b1, b2 = m * u * a, u * abs(t) + (1 + u) * m * m * u * u * a
    ps = [x * y for x, y in zip(xs, reversed(xs))]; q = sum(map(abs, ps)); low = m * Fraction(1, 1 << (1074 if n == 64 else 149))
    e3 = abs(out[3*i+2] - sum(ps)); b3 = u * (m * (q + u * q + low) + q) + low
    if e1 > b1 or e2 > b2 or e3 > b3: print('WRONG', n, [float(x) for x in xs]); bad += 1
    if b1: worst = [max(worst[0], e1 / b1), max(worst[1], e2 / b2), max(worst[2], e3 / b3)]
  for e in ('.pml', '.exe'):
    if not bad: os.remove(f + e)
  print(f'{count} cases, {bad} errors, largest error / bound: ' + ', '.join(f'{float(w):.2f}' for w in worst))
  sys.exit(bad > 0)
main()
