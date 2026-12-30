#!/usr/bin/env python3
"""Compare the operations on the bits of the machine integers with Python, in the interpreter
and in the compiled programs.

Usage: tests/random_bits.py SEED NUMBER, from the root of the repository, after dune build."""
import os, random, subprocess, sys
PML = '_build/default/src/pml.exe'
r = random.Random(int(sys.argv[1])); count = int(sys.argv[2]); f = f'bench/bits{sys.argv[1]}'

def signed(n, x): return x - 2 ** n if x >= 2 ** (n-1) else x
def number(n):
  x = r.randrange(2 ** n) >> r.choice([0, 0, n // 2, n - 3])
  return (2 ** n - 1 - x) if r.random() < .3 else x
texts = []
for _ in range(count):
  n = r.choice([8, 16, 32, 64]); s = r.random() < .5; op = r.choice(['and', 'or', 'xor', 'shl', 'shr'])
  x, y = number(n), number(n)
  if op in ('shl', 'shr') and r.random() < .8: y = r.randrange(min(2 ** (n-1), n + 70))
  if op == 'and': z = x & y
  elif op == 'or': z = x | y
  elif op == 'xor': z = x ^ y
  elif op == 'shl': z = (x << y) % 2 ** n if y < n else 0
  else: z = ((signed(n, x) if s else x) >> min(y, n)) % 2 ** n if (y < n or s) else 0
  c = 'i' if s else 'u'
  num = lambda v: f'({signed(n, v) if s else v}{c}{n})'
  eq = '=?' + ('' if (n, s) == (64, False) else ('ᵢ' if s else '') + str(n).translate(str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')))
  texts.append(f'{c}{n}_{op} {num(x)} {num(y)} {eq} {num(z)}')
libs = [f'{u}int{n}' for u in ('', 'u') for n in (8, 16, 32, 64)]
with open(f + '.pml', 'w') as ch:
  ch.write(''.join(f'include lib.{l}\n' for l in libs))
  ch.write('val verify : bool ⇒ {} = fun b { if b { print "." } else { print "X" } }\n')
  ch.write(''.join(f'val test{i} : {{}} = verify ({t})\n' for i, t in enumerate(texts)))
bad = 0
def look(name, out):
  global bad
  res = ''.join(l for l in out.split('\n') if l and set(l) <= set('.X'))
  if len(res) != count: print(name, 'failed:', out[-800:]); bad += 1
  for t, c in zip(texts, res):
    if c == 'X': print(name, 'WRONG', t); bad += 1
def run(cmd): return subprocess.run(cmd, capture_output=True, text=True)
look('interpreter', run([PML, '--quiet', '--recompile', f + '.pml']).stdout)
for opt in (['--constants', '0', '-O0'], ['--constants', '0', '-O3'], []):
  p = run([PML, '--quiet'] + opt + ['-c', f + '.pml', '-o', f + '.exe'])
  if p.returncode: print(opt, (p.stdout + p.stderr)[-600:]); bad += 1
  else: look(' '.join(opt) or 'constants', run([f + '.exe']).stdout)
for e in ('.pml', '.exe', '.pmi', '.mem'):
  if os.path.exists(f + e) and not bad: os.remove(f + e)
print(count, 'operations,', bad, 'errors'); sys.exit(bad > 0)
