#!/usr/bin/env python3
"""Compare the LU decomposition of examples/lu.pml with the initial matrix, with exact numbers: the bounds of
examples/lu_error.pml must hold for the compiled program.

Usage: tests/random_lu.py SEED NUMBER, from the root of the repository, after dune build."""
import os, random, subprocess, sys
from fractions import Fraction

PML = '_build/default/src/pml.exe'
u, low = Fraction(1, 2 ** 53), Fraction(1, 2 ** 1074)

def main():
  r = random.Random(int(sys.argv[1])); count = int(sys.argv[2]); f = f'bench/lu{sys.argv[1]}'
  ms = []
  for _ in range(count):
    n = r.randrange(1, 7); span = r.choice([0, 3, 30, 300])
    ms.append([[r.choice([-1, 1]) * r.random() * 2.0 ** r.randrange(-span, span + 1) for _ in range(n)] for _ in range(n)])
  with open(f + '.pml', 'w') as ch:
    ch.write(''.join(f'include lib.{l}\n' for l in ('bool', 'uint64', 'array', 'uint64_order', 'uint64_rec', 'vector',
                                                    'matrix', 'float64', 'float_string', 'string_print')) + 'include examples.lu\n')
    ch.write('''val show_all : ∀n∈uint64, square⟨float64,n⟩ ⇒ {} = fun n t {
  use leq_refl64 n;
  down n (fun i s { down n (fun j s { print_str (f64_to_hexa (matrix_get n n t i j)); print "\\n" }) (sized n) {} s })
    (sized n) {} {} }
''')
    lit = lambda x: x.hex() + 'f64'
    for k, m in enumerate(ms):
      n = len(m)
      row = lambda l: ' else { '.join([f'if j =? {j}u64 {{ {lit(x)} }}' for j, x in enumerate(l)] + ['0f64 ' + '}' * n])
      body = ' else { '.join([f'if i =? {i}u64 {{ {row(l)} }}' for i, l in enumerate(m)] + ['0f64 ' + '}' * n])
      ch.write(f'val m{k} : uint64 ⇒ uint64 ⇒ float64 = fun i j {{ {body} }}\n'
               f'val r{k} : {{}} = show_all {n-1}u64 (lu 2u64 {n-1}u64 (matrix_init {n-1}u64 {n-1}u64 {{}} m{k}))\n')
  c = subprocess.run([PML, '--quiet', '--constants', '0', '-c', f + '.pml', '-o', f + '.exe'], capture_output=True, text=True)
  if c.returncode: sys.exit((c.stdout + c.stderr)[-900:])
  out = subprocess.run([f + '.exe'], capture_output=True, text=True).stdout.split(); bad = tested = 0; worst = Fraction(0)
  for m in ms:
    n = len(m); w = [float.fromhex(s) for s in out[:n * n]]; out = out[n * n:]
    c = [[w[(n - 1 - i) * n + (n - 1 - j)] for j in range(n)] for i in range(n)]
    if not all(x - x == 0 for l in c for x in l): continue
    c = [[Fraction(x) for x in l] for l in c]
    for i in range(n):
      for j in range(n):
        p = min(i, j); ps = [c[i][k] * c[k][j] for k in range(p)]; a = Fraction(m[i][j]); q = sum(map(abs, ps))
        z = abs(a) + q + u * q + p * low
        bound = p * u * z + u * q + p * low
        if j < i: bound += u * (z + p * u * z) + low * abs(c[j][j])
        e = abs(a - sum(ps) - (c[i][j] if i <= j else c[i][j] * c[j][j])); tested += 1
        if e > bound: print('WRONG', i, j, m); bad += 1
        elif bound: worst = max(worst, e / bound)
  if out: print('too many results'); bad += 1
  for e in ('.pml', '.exe'):
    if not bad: os.remove(f + e)
  print(f'{count} matrices, {tested} numbers, {bad} errors, largest error / bound: {float(worst):.2f}'); sys.exit(bad > 0)
main()
