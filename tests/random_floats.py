#!/usr/bin/env python3
"""Compare the operations on floating point numbers in the interpreter, in the compiled programs
and in C, on special values and random ones, some of them close to the middle of two numbers.

Usage: tests/random_floats.py SEED NUMBER, from the root of the repository, after dune build."""
import math, os, random, struct, subprocess, sys

PML = '_build/default/src/pml.exe'
def pack(n, x): return struct.unpack('<Q' if n == 64 else '<I', struct.pack('<d' if n == 64 else '<f', x))[0]
def unpack(n, b): return struct.unpack('<d' if n == 64 else '<f', struct.pack('<Q' if n == 64 else '<I', b))[0]

def number(r, n):
  top = 2 ** n
  c = r.randrange(6)
  if c == 0: return r.choice([0, 1 << (n-1), pack(n, 1.0), pack(n, -1.0), pack(n, 0.1), 1, 2, pack(n, 3.0),
                              pack(n, math.inf), pack(n, -math.inf), pack(n, math.inf) - 1])
  if c == 1: return pack(n, float(r.randrange(-1000, 1000)))
  b = r.randrange(top)
  if c == 2:                                   # exponents close to the one of 1
    m = 52 if n == 64 else 23; e = 1023 if n == 64 else 127
    b = (r.randrange(2) << (n-1)) | ((e + r.randrange(-30, 30)) << m) | r.randrange(2 ** m)
    if r.random() < .5: b &= ~((1 << (m // 2)) - 1)
  x = unpack(n, b)
  return b if x == x else pack(n, 1.0)

def literal(n, b):
  x = unpack(n, b)
  if math.isinf(x): return ('' if x > 0 else '-') + 'inf'
  s = x.hex() if b % 3 == 0 else ('%.17g' if n == 64 else '%.9g') % x
  return s + f'f{n}'

def pml_num(n, b):
  s = literal(n, b)
  if s == 'inf': return f'f{n}_infinity'
  if s == '-inf': return f'(f{n}_opp f{n}_infinity)'
  return f'({s})' if s[0] == '-' else s

def cases(r, count):
  out = []
  for _ in range(count):
    n = r.choice([32, 64]); s = '' if n == 64 else '₃₂'
    x, y, z = (number(r, n) for _ in range(3))
    op = r.choice(['+', '-', '*', '/', 'sqrt', 'fma', '<', '≤', '=?', 'conv', 'i64', 'u64', 'toi', 'tou', 'bits', 'of_bits'])
    a, b, c = (pml_num(n, v) for v in (x, y, z))
    f = f'x{n}'
    X, Y, Z = (f'{f}({v}ull)' for v in (x, y, z))
    t = 'double' if n == 64 else 'float'; l = '' if n == 64 else 'f'
    if op == 'fma' and r.random() < .5:        # a small number after the product
      z = pack(n, unpack(n, z) * 2.0 ** -r.randrange(20, 60) if not math.isinf(unpack(n, z)) else 1.0)
      c = pml_num(n, z); Z = f'{f}({z}ull)'
    if op == 'fma' and r.random() < .7:        # the product is in the middle of two numbers
      m = 53 if n == 64 else 24
      i = r.randrange(2 ** (m // 2 - 1), 2 ** (m // 2)) | 1
      j = (2 ** m // i + r.randrange(1, 2 ** (m // 2 - 2))) | 1
      z = pack(n, r.choice([-1, 1]) * 2.0 ** -r.randrange(1, 90))
      a, X = pml_num(n, pack(n, float(i))), f'{f}({pack(n, float(i))}ull)'
      b, Y = pml_num(n, pack(n, float(j))), f'{f}({pack(n, float(j))}ull)'
      c, Z = pml_num(n, z), f'{f}({z}ull)'
    if op in '+-*/': e, d, k = f'{a} {op}ᶠ{s} {b}', f'{X} {op} {Y}', n
    elif op == 'sqrt': e, d, k = f'f{n}_sqrt {a}', f'sqrt{l}({X})', n
    elif op == 'fma': e, d, k = f'f{n}_fma {a} {b} {c}', f'fma{l}({X}, {Y}, {Z})', n
    elif op in ('<', '≤', '=?'):
      if op == '=?' and r.random() < .5: b, Y = a, X
      e, d, k = f'{a} {op}ᶠ{s} {b}', f'{X} {dict(zip("<≤=", ["<", "<=", "=="]))[op[0]]} {Y}', 0
    elif op == 'conv':
      e, d, k = ((f'f32_of_f64 {a}', f'(float){X}', 32) if n == 64 else (f'f32_to_f64 {a}', f'(double){X}', 64))
    elif op in ('i64', 'u64'):
      i = r.randrange(2 ** 64) >> r.choice([0, 0, 1, 5, 11, 30])
      if r.random() < .5: i &= ~((1 << r.randrange(40)) - 1); i |= r.choice([0, 1])
      if r.random() < .5:                      # close to the middle of two numbers
        m = 54 if n == 64 else 25; k = r.randrange(0, 65 - m)
        i = ((r.randrange(2 ** (m-1), 2 ** m) | 1) << k) + r.choice([0, 1, -1])
      if op == 'i64':
        i = i - 2 ** 64 if i >= 2 ** 63 else i
        e, d, k = f'f{n}_of_i64 ({i}i64)', f'({t})(int64_t){i % 2**64}ull', n
      else: e, d, k = f'f{n}_of_u64 {i}u64', f'({t}){i}ull', n
    elif op == 'bits':
      if r.random() < .2: a, X = f'(0f{n} /ᶠ{s} 0f{n})', 'NAN'
      e, d, k = f'f{n}_to_bits {a}', f'b{n}({X})', 0 - n
    elif op == 'of_bits':
      if r.random() < .3: x |= (0x7FF << 52) if n == 64 else (0xFF << 23)
      e, d, k = f'f{n}_of_bits {x}u{n}', f'x{n}({x}ull)', n
    elif op == 'toi': e, d, k = f'f{n}_to_i64 {a}', f'toi({X})', -1
    else: e, d, k = f'f{n}_to_u64 {a}', f'tou({X})', -2
    out.append((e, d, k))
  return out

# each result is printed with integers, since PML does not print the bits
HEAD = '''include lib.uint64
include lib.int64
include lib.uint32
include lib.float64
include lib.float32
include tests.compute.print
val same64 : float64 ⇒ float64 ⇒ bool = fun x y {
  if x =?ᶠ y { if x =?ᶠ 0f64 { 1f64 /ᶠ x =?ᶠ 1f64 /ᶠ y } else { true } }
  else { if f64_is_nan x { f64_is_nan y } else { false } } }
val same32 : float32 ⇒ float32 ⇒ bool = fun x y {
  if x =?ᶠ₃₂ y { if x =?ᶠ₃₂ 0f32 { 1f32 /ᶠ₃₂ x =?ᶠ₃₂ 1f32 /ᶠ₃₂ y } else { true } }
  else { if f32_is_nan x { f32_is_nan y } else { false } } }
val verify : bool ⇒ {} = fun b { if b { print "." } else { print "X" } }
'''
CHEAD = '''#include <stdio.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
static double x64(uint64_t b) { double x; memcpy(&x, &b, 8); return x; }
static float x32(uint64_t b) { uint32_t c = b; float x; memcpy(&x, &c, 4); return x; }
static uint64_t b64(double x) { uint64_t b; if (x != x) return 0x7FF8000000000000; memcpy(&b, &x, 8); return b; }
static uint64_t b32(float x) { uint32_t b; if (x != x) return 0x7FC00000; memcpy(&b, &x, 4); return b; }
static int64_t toi(double x) { return x != x ? 0 : x >= 0x1p63 ? INT64_MAX : x <= -0x1p63 ? INT64_MIN : (int64_t)x; }
static uint64_t tou(double x) { return x != x || x <= 0 ? 0 : x >= 0x1p64 ? UINT64_MAX : (uint64_t)x; }
int main() {
'''
def main():
  r = random.Random(int(sys.argv[1])); l = cases(r, int(sys.argv[2])); f = f'bench/floats{sys.argv[1]}'
  with open(f + '.c', 'w') as ch:
    ch.write(CHEAD)
    for (_, d, k) in l:
      v = {64: 'b64', 32: 'b32'}.get(k, '(uint64_t)')
      ch.write(f'  printf("%llu\\n", (unsigned long long){v}({d}));\n')
    ch.write('}\n')
  subprocess.run(['clang', '-w', '-O0', '-ffp-contract=off', f + '.c', '-o', f + '.exe', '-lm'], check=True)
  ref = [int(s) for s in subprocess.run([f + '.exe'], capture_output=True, text=True).stdout.split()]
  # small functions, since the interpreter keeps all the terms of a definition
  body, texts = '', []
  for i, ((e, _, k), v) in enumerate(zip(l, ref)):
    if k in (32, 64):
      w = f'f{k}_nan' if unpack(k, v) != unpack(k, v) else pml_num(k, v)
      t = f'same{k} ({e}) {w}'
    elif k == 0: t = e if v else f'if {e} {{ false }} else {{ true }}'
    elif k == -1: t = f'({e}) =?ᵢ₆₄ ({v - 2**64 if v >= 2**63 else v}i64)'
    elif k == -32: t = f'({e}) =?₃₂ {v}u32'
    else: t = f'({e}) =? {v}u64'
    texts.append(t); body += f'val main{i} : {{}} = verify ({t})\n'
  with open(f + '.pml', 'w') as ch: ch.write(HEAD + body + 'val last : {} = print "\\n"\n')
  bad = 0
  def look(name, out):
    nonlocal bad
    dots = [x for x in out.split('\n') if set(x) <= set('.X') and x]
    res = ''.join(dots)
    if len(res) != len(l): print(name, 'failed:', out[:800]); bad += 1; return
    for i, c in enumerate(res):
      if c == 'X': print(name, 'WRONG', texts[i], '--', l[i][1]); bad += 1
  look('interpreter', subprocess.run([PML, '--quiet', '--recompile', f + '.pml'], capture_output=True, text=True).stdout)
  for opt in (['--constants', '0', '-O0'], ['--constants', '0', '-O3'], []):
    p = subprocess.run([PML, '--quiet'] + opt + ['-c', f + '.pml', '-o', f + '.exe'], capture_output=True, text=True)
    if p.returncode: print(opt, (p.stdout + p.stderr)[-600:]); bad += 1; continue
    look(' '.join(opt) or 'constants', subprocess.run([f + '.exe'], capture_output=True, text=True).stdout)
  for e in ('.c', '.pml', '.exe', '.pmi', '.mem'):
    if os.path.exists(f + e) and not bad: os.remove(f + e)
  print(len(l), 'operations,', bad, 'errors'); sys.exit(bad > 0)
main()
