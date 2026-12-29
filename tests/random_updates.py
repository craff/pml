#!/usr/bin/env python3
"""Random programs with [update]: when the compiler accepts one, the result must be the same as
without [update].

Usage: tests/random_updates.py FIRST LAST, from the root of the repository, after dune build.
The numbers are the seeds. A wrong program is written in bench/wrongN.pml."""
import os, random, re, subprocess, sys

PRE='''include lib.bool
include lib.nat
include lib.uint64
type rec tree = [ Leaf ; Node of { c : bool ; l : tree ; k : uint64 ; r : tree } ]
val rec hash : tree ⇒ uint64 ⇒ uint64 = fun t acc { case t { Leaf → (acc * 31u64 + 7u64) % 1000003u64 | Node[n] → hash n.r ((hash n.l ((acc * 33u64 + n.k) % 1000003u64) * 3u64 + (if n.c { 1u64 } else { 2u64 })) % 1000003u64) } }
val rec build : nat ⇒ uint64 ⇒ tree = fun n k { case n { Zero → Leaf | S[m] → Node[{ c = k % 2u64 =? 0u64, l = build m ((k * 3u64 + 1u64) % 1009u64), k = k, r = build m ((k * 5u64 + 2u64) % 1009u64) }] } }
val key : tree ⇒ uint64 = fun t { case t { Leaf → 0u64 | Node[n] → n.k } }
'''
POST='''
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k { Zero → {} | S[k] → print_digits k (n / 2u64); if n % 2u64 =? 0u64 { print "0" } else { print "1" } } }
val rec loop : nat ⇒ uint64 ⇒ tree ⇒ uint64 = fun n a t { case n { Zero → hash t a | S[m] → let x = f2 m (build 4 (a % 1009u64)) t; loop m (hash x a) (build 3 (a % 7u64)) } }
val rec mix : nat ⇒ uint64 ⇒ uint64 = fun n x { case n { Zero → (x * 5u64 + 3u64) % 1009u64 | S[n] → mix n (mix n x) } }
close hash build key loop mix print_digits f0 f1 f2
val main : {} = print_digits 20 (loop 12 (mix 18 SEEDu64) Leaf)
'''
class G:
  def __init__(s,r): s.r=r; s.n=0
  def new(s,p): s.n+=1; return f'{p}{s.n}'
  def num(s,trees,recs):
    c=s.r.randrange(4)
    if recs and c<3: return f'({s.r.choice(recs)[0]}.k + {s.r.randrange(9)}u64)'
    if trees and c==3: return f'key {s.r.choice(trees)}'
    return f'{s.r.randrange(50)}u64'
  def tree(s,trees,recs,fs):
    c=s.r.randrange(10)
    if recs and c<4:
      n=s.r.choice(recs); return f'{n[0]}.{s.r.choice("lr")}'
    if recs and c==4: return f'Node[{s.r.choice(recs)[0]}]'
    if c<8 or not trees: return s.r.choice(trees)
    return 'Leaf'
  def node(s,trees,recs,fs,n=None):
    def f(x):
      if n and s.r.random()<.6: return f'{n}.{x}'
      return s.tree(trees,recs,fs)
    c=s.r.choice(['true','false']+([f'{n}.c']*3 if n else []))
    k=f'{n}.k' if n and s.r.random()<.5 else s.num(trees,recs)
    return f'Node[{{ c = {c}, l = {f("l")}, k = {k}, r = {f("r")} }}]'
  def body(s,d,trees,recs,fs,rec):
    r=s.r
    if d==0:
      c=r.randrange(6)
      if recs and c<3:
        n,t=r.choice(recs); return f'update {t} ({s.node(trees,recs,fs,n)})'
      if c==3: return s.node(trees,recs,fs)
      return s.tree(trees,recs,fs)
    c=r.randrange(12)
    if c<3 or not recs:
      t=r.choice(trees); n=s.new('n'); 
      a=s.body(0 if r.random()<.7 else d-1,trees,recs,fs,rec); b=s.body(d-1,trees,recs+[(n,t)],fs,rec)
      return f'case {t} {{ Leaf → {a} | Node[{n}] → {b} }}'
    x=s.new('x')
    if c<7 and (fs or rec):
      cand=list(fs)+(['REC'] if rec else [])
      f=r.choice(cand)
      if f=='REC':
        e=f'{rec[0]} {rec[1]} {s.atom(trees,recs)} {s.atom(trees,recs)}'
      else: e=f'{f[0]} {f[1]} {s.atom(trees,recs)} {s.atom(trees,recs)}'
    elif c<10:
      n,t=r.choice(recs); e=f'update {t} ({s.node(trees,recs,fs,n)})'
    else: e=s.tree(trees,recs,fs)
    return f'let {x} : tree = {e}; '+s.body(d-1,trees+[x],recs,fs,rec)
  def atom(s,trees,recs):
    if recs and s.r.random()<.4: return s.r.choice(recs)[1]
    if recs and s.r.random()<.5: return f'{s.r.choice(recs)[0]}.{s.r.choice("lr")}'
    return s.r.choice(trees)
def gen(seed):
  r=random.Random(seed); g=G(r); out=PRE; fs=[]
  for i in range(3):
    f=f'f{i}'
    a=g.body(r.randrange(0,3),['t','u'],[],fs,None)
    b=g.body(r.randrange(2,6),['t','u'],[],fs,(f,'m'))
    out+=f'val rec {f} : nat ⇒ tree ⇒ tree ⇒ tree = fun m0 t u {{ case m0 {{ Zero → {a}\n  | S[m] → {b} }} }}\n'
    fs.append((f,str(r.randrange(1,3))))
  return out+POST.replace('SEED',str(seed%1000))
def plain(p):
  return re.sub(r'update \w+ \(','(',p)

def files(f): return [f + e for e in ('.pml', '.pmi', '.mem', '.exe')]

def run(name, text):
  f = 'bench/' + name
  with open(f + '.pml', 'w') as ch: ch.write(text)
  cmd = ['_build/default/src/pml.exe', '--quiet', '--constants', '0', '-O0', '-c', f + '.pml',
         '-o', f + '.exe']
  try:
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    log = p.stdout + p.stderr
    if not os.path.exists(f + '.exe'):
      return ('refused' if 'no update' in log else 'error', log)
    p = subprocess.run([f + '.exe'], capture_output=True, text=True, timeout=20)
    return (p.returncode, p.stdout)
  except subprocess.TimeoutExpired: return ('timeout', '')
  finally:
    for e in files(f):
      if os.path.exists(e): os.remove(e)

if __name__ == '__main__':
  count = {}
  for seed in range(int(sys.argv[1]), int(sys.argv[2])):
    p = gen(seed)
    (code, out) = run(f'random{seed}', p)
    if code == 'refused' or code == 'error': res = code   # an error is unreachable code
    elif (code, out) == run(f'random{seed}', plain(p)): res = 'same'
    else:
      res = 'WRONG'
      with open(f'bench/wrong{seed}.pml', 'w') as ch: ch.write(p)
      print('WRONG', seed)
    count[res] = count.get(res, 0) + 1
  print(count)
  sys.exit('WRONG' in count)
