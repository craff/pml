#!/usr/bin/env python3
"""Random programs with [update], where the blocks are hidden in closures, lazy values, tasks,
records and arrays. The updates that the compiler refuses are replaced by copies, and the result
must be the same as with copies only.

Usage: tests/random_suspensions.py FIRST LAST [OPTIONS], from the root of the repository, after
dune build. The options are given to the compiler. A wrong program is written in bench/."""
import os, random, re, subprocess, sys

PRE = '''include lib.nat
include lib.uint64
include lib.array
include tests.compute.print
type r = { x : uint64 ; y : uint64 }
type two = { a : r ; b : r }
type hid⟨a⟩ = { h : a ; n : uint64 }
val rec long : nat ⇒ uint64 ⇒ uint64 = fun n x { case n { 0 → x % 9u64 + 1u64 | S[n] → long n (long n x) } }
val say : uint64 ⇒ {} = fun x { print_nat (to_nat (x % 60u64)); print " " }
val rec mk : nat ⇒ uint64 ⇒ r = fun n s { case n { 0 → { x = s, y = s + 1u64 } | S[n] → mk n s } }
val rec idn : ∀a, nat ⇒ a ⇒ a = fun n x { case n { 0 → x | S[n] → idn n x } }
val rec val_ : nat ⇒ r ⇒ uint64 = fun n t { case n { 0 → t.x + 3u64 * t.y | S[n] → val_ n t } }
val rec run : ∀a b, nat ⇒ (a ⇒ b) ⇒ a ⇒ b = fun n f x { case n { 0 → f x | S[n] → run n f x } }
close long mk idn val_ run
'''
TYPE = { 'r': 'r', 'l': 'lazy⟨r⟩', 'p': 'parallel⟨r⟩', 'f': 'nat ⇒ r', 'b': 'two', 'o': 'array⟨uint64,r⟩' }

class G:
  def __init__(s, r): s.r = r; s.n = 0; s.bumps = ''
  def new(s):
    s.n += 1
    return f'v{s.n}'
  def pick(s, env, t):
    l = [x for (x, u) in env if u == t]
    return s.r.choice(l[-4:]) if l else None
  def bump(s):
    s.n += 1
    n = f'bump{s.n}'
    f = s.r.choice(['x = t.x + 7u64, y = t.y', 'x = t.x, y = t.y + 7u64', 'x = t.y, y = t.x + 5u64'])
    s.bumps += (f'val rec {n} : nat ⇒ r ⇒ r = fun n t {{ case n {{ 0 → update t {{ {f} }} '
                f'| S[n] → {n} n t }} }}\nclose {n}\n')
    return n
  # an expression that gives a record
  def rec(s, env, d=2):
    c = s.r.randrange(14)
    x = s.pick(env, 'r')
    if x is None or c == 0: return f'mk 1 (s + {s.r.randrange(9)}u64)'
    if c < 5 and d > 0: return f'{s.bump()} 1 ({s.rec(env, d-1)})'
    for (i, t, f) in ((5, 'l', 'force {}'), (6, 'l', 'force {}'), (7, 'p', 'force {}'), (8, 'f', '{} 1'),
                      (9, 'b', '{}.a'), (10, 'b', '{}.b')):
      y = s.pick(env, t)
      if c == i and y: return f.format(y)
    if c == 11: return f'idn 1 {x}'
    if c == 12 and d > 0: return f'run 1 (fun z {{ {s.rec(env + [("z", "r")], d-1)} }}) {x}'
    return x
  def value(s, env, t):
    y = s.pick(env, t)
    if y and s.r.random() < .3: return f'idn 1 {y}'
    v = s.make(env, t)
    return f'idn 1 ({v})' if s.r.random() < .5 else v
  def make(s, env, t):
    if t == 'r': return s.rec(env)
    if t == 'l': return f'lazy {{ {s.block(env, 1)} }}'
    if t == 'p': return f'parallel {{ {s.block(env, 1)} }}'
    if t == 'f': return f'fun n {{ {s.rec(env)} }}'
    if t == 'b': return '{ ' + f'a = {s.atom(env)}, b = {s.atom(env)}' + ' }'
    return f'array_make 0u64 3u64 {s.atom(env)}'
  def atom(s, env): return s.pick(env, 'r') or 'mk 1 s'
  def lets(s, env, n):
    out = ''
    for _ in range(n):
      if s.r.random() < .3 and s.pick(env, 'r'):
        out += f'say (val_ 1 ({s.rec(env, 0)})); '
      else:
        t = s.r.choice('rrrrlpfb'); x = s.new()
        out += f'let {x} : {TYPE[t]} = {s.value(env, t)}; '
        env = env + [(x, t)]
    return out, env
  def block(s, env, n):
    # tasks do not print: the order of their results is not fixed
    x = s.new()
    return f'let {x} : r = {s.rec(env)}; {s.rec(env + [(x, "r")])}'

def gen(seed):
  r = random.Random(seed); g = G(r)
  t = r.choice('rlpfb')
  l1, e1 = g.lets([], r.randrange(3, 7))
  hid = g.value(e1, t)
  l1 += f'let h : {TYPE[t]} = {hid}; '
  # change a block that may be hidden in the result
  l2, x = '', g.pick(e1, 'r')
  if x and r.random() < .7: l2 = f'let u : r = {g.bump()} 1 {x}; say (val_ 1 u); '
  l2 += g.lets(e1, r.randrange(0, 2))[0]
  first = (f'val rec first : nat ⇒ uint64 ⇒ hid⟨{TYPE[t]}⟩ = fun m s {{ case m {{ S[m] → first m s | 0 → '
           f'{l1}{l2}{{ h = h, n = s }} }} }}\nclose first\n')
  l3, e3 = g.lets([('h', t)], r.randrange(2, 6))
  last = ''.join(f'say (val_ 1 {x}); ' for (x, u) in e3 if u == 'r')
  last += ''.join(f'say (val_ 1 (force {x})); ' for (x, u) in e3 if u in 'lp')
  last += ''.join(f'say (val_ 1 ({x} 1)); ' for (x, u) in e3 if u == 'f')
  last += ''.join(f'say (val_ 1 {x}.a); say (val_ 1 {x}.b); ' for (x, u) in e3 if u == 'b')
  main = (f'val f : uint64 ⇒ {{}} = fun s {{ let z = first 1 s; let h : {TYPE[t]} = z.h; {l3}{last}print "\\n" }}\n'
          f'val main : {{}} = f (long 18 {seed % 7 + 1}u64)\n')
  return PRE + g.bumps + first + main

def compile_(name, text, options):
  f = 'bench/' + name
  with open(f + '.pml', 'w') as ch: ch.write(text)
  p = subprocess.run(['_build/default/src/pml.exe', '--quiet', '--constants', '0', '-O0'] + options
                     + ['-c', f + '.pml', '-o', f + '.exe'], capture_output=True, text=True, timeout=120)
  return os.path.exists(f + '.exe'), p.stdout + p.stderr

def clean(name):
  for e in ('.pml', '.pmi', '.mem', '.exe'):
    if os.path.exists(f'bench/{name}{e}'): os.remove(f'bench/{name}{e}')

def execute(name):
  p = subprocess.run([f'bench/{name}.exe'], capture_output=True, text=True, timeout=20)
  return (p.returncode, p.stdout)

def test(seed, options):
  name, text = f'susp{seed}', gen(seed)
  total = text.count('update ')
  try:
    ok, _ = compile_(name, text.replace('update t', ''), options)
    if not ok: return 'invalid', 0, total, text
    copy = execute(name); clean(name)
    while True:
      ok, log = compile_(name, text, options)
      if ok: break
      lines = text.split('\n')
      bad = {int(i) for i in re.findall(r'pml:(\d+):\d+: no update', log)}
      if not bad: return 'error', 0, total, log
      for i in bad: lines[i-1] = lines[i-1].replace('update t', '')
      text = '\n'.join(lines); clean(name)
    # the schedule of the tasks may change
    same = all(execute(name) == copy for _ in range(3))
    return ('same' if same else 'WRONG'), text.count('update t'), total, text
  finally: clean(name)

if __name__ == '__main__':
  count, accepted, updates = {}, 0, 0
  for seed in range(int(sys.argv[1]), int(sys.argv[2])):
    res, n, total, text = test(seed, sys.argv[3:])
    count[res] = count.get(res, 0) + 1; accepted += n; updates += total
    if res == 'WRONG':
      with open(f'bench/wrong_susp{seed}.pml', 'w') as ch: ch.write(text)
    if res != 'same': print(res, seed, text[:200] if res == 'error' else '', flush=True)
  print(count, f'{accepted} updates accepted, on {updates}')
  sys.exit('WRONG' in count)
