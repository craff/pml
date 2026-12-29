#!/usr/bin/env python3
"""A value has another name, hidden in a block, a closure, an array, a lazy value... or in
several of them. It is updated with one name and read with the other: when the compiler accepts
the program, the result must be the same as without [update].

Usage: tests/hidden_aliases.py FIRST LAST LAYERS, from the root of the repository, after dune
build. The numbers are the seeds. A wrong program is written in bench/hiddenN.pml."""
import random,sys,re,subprocess,os
PRE='''include lib.bool
include lib.nat
include lib.uint64
include lib.array
type r = { x : uint64 ; y : uint64 }
type c = [ A ; B of { p : uint64 ; q : uint64 } ]
type d = { c : r ; z : uint64 }
type box⟨a⟩ = { v : a ; n : uint64 }
type two⟨a⟩ = [ One of a ; Two of { f : a ; s : a } ; Nil ]
type rec ls⟨a⟩ = [ N ; C of { h : a ; t : ls⟨a⟩ } ]
val rec long : nat ⇒ uint64 ⇒ uint64 = fun n x { case n { 0 → x % 9u64 + 1u64 | S[n] → long n (long n x) } }
val say : uint64 ⇒ {} = fun x { if x < 20u64 { print "a" } else { if x < 100u64 { print "b" } else { if x < 200u64 { print "c" } else { if x < 400u64 { print "d" } else { print "e" } } } } }
val rec idn : ∀a, nat ⇒ a ⇒ a = fun n x { case n { 0 → x | S[n] → idn n x } }
val rec run : ∀a, nat ⇒ (a ⇒ uint64) ⇒ a ⇒ uint64 = fun n f x { case n { 0 → f x | S[n] → run n f x } }
val rec w_ls : ∀a, nat ⇒ a ⇒ ls⟨a⟩ = fun n x { case n { 0 → C[{ h = x, t = N }] | S[n] → C[{ h = x, t = w_ls n x }] } }
val rec mapls : ∀a b, (a ⇒ b) ⇒ ls⟨a⟩ ⇒ ls⟨b⟩ = fun f l { case l { N → N | C[c] → C[{ h = f c.h, t = mapls f c.t }] } }
val comp : ∀a b c, (b ⇒ c) ⇒ (a ⇒ b) ⇒ a ⇒ c = fun g f x { g (f x) }
val const : ∀a b, a ⇒ b ⇒ a = fun x y { x }
val flip : ∀a b c, (a ⇒ b ⇒ c) ⇒ b ⇒ a ⇒ c = fun f x y { f y x }
type corec st⟨a⟩ = lazy⟨{ hd : a ; tl : st⟨a⟩ }⟩
val rec same : ∀a, a ⇒ st⟨a⟩ = fun x { lazy { { hd = x, tl = same x } } }
val rec r_ls : ∀a, ls⟨a⟩ ⇒ (a ⇒ uint64) ⇒ uint64 = fun l k { case l { N → 0u64 | C[c] → case c.t { N → k c.h | C[_] → r_ls c.t k } } }
'''
# name: (type, how to hide @, how to read it: K is the rest, with the variable V)
W={
'box':('box⟨%s⟩','{ v = @, n = 1u64 }','(let V = @.v; K)'),
'one':('two⟨%s⟩','One[@]','(case @ { One[V] → K | Two[z] → 0u64 | Nil → 0u64 })'),
'two':('two⟨%s⟩','Two[{ f = @, s = @ }]','(case @ { One[z] → 0u64 | Nil → 0u64 | Two[z] → let V = z.s; K })'),
'clos':('(uint64 ⇒ %s)','(fun i { @ })','(let V = @ 1u64; K)'),
'cps':('((%s ⇒ uint64) ⇒ uint64)','(fun k { k @ })','(@ (fun V { K }))'),
'lazy':('(lazy⟨%s⟩)','lazy { @ }','(let V = force @; K)'),
'par':('(parallel⟨%s⟩)','(parallel { @ })','(let V = force @; K)'),
'arr':('array⟨uint64,%s⟩','(array_make 0u64 5u64 @)','(if inside @ 2u64 { let V = array_get @ 2u64; K } else { 0u64 })'),
'arrs':('array⟨uint64,%s⟩','(let a = array_make 0u64 5u64 @; if inside a 2u64 { array_set a 2u64 @ } else { a })','(if inside @ 2u64 { let V = array_get @ 2u64; K } else { 0u64 })'),
'arri':('array⟨uint64,%s⟩','(array_init 0u64 5u64 (fun i { @ }))','(if inside @ 2u64 { let V = array_get @ 2u64; K } else { 0u64 })'),
'arrm':('array⟨uint64,%s⟩','(array_map (fun i { @ }) (array_make 0u64 5u64 1u64))','(if inside @ 3u64 { let V = array_get @ 3u64; K } else { 0u64 })'),
'ls':('ls⟨%s⟩','(w_ls 2 @)','(r_ls @ (fun V { K }))'),
'id':('%s','(idn 1 @)','(let V = idn 2 @; K)'),
'pair':('two⟨box⟨%s⟩⟩','One[{ v = @, n = 3u64 }]','(case @ { One[z] → let V = z.v; K | Two[z] → 0u64 | Nil → 0u64 })'),
'if':('%s','(if long 3 4u64 < 100u64 { @ } else { idn 1 @ })','(run 1 (fun V { K }) @)'),
'part':('(uint64 ⇒ uint64 ⇒ %s)','(fun i { let z = i + 1u64; fun j { if j < z { @ } else { @ } } })','(let g = @ 1u64; let V = g 5u64; K)'),
'church':(lambda t:f'(({t} ⇒ {t} ⇒ uint64) ⇒ uint64)','(fun k { k @ @ })','(@ (fun z V { K }))'),
'mapls':('ls⟨%s⟩','(mapls (fun i { @ }) (w_ls 1 1u64))','(r_ls @ (fun V { K }))'),
'mapid':('ls⟨%s⟩','(mapls (fun x { x }) (w_ls 1 @))','(r_ls (mapls (idn 1) @) (fun V { K }))'),
'const':('(uint64 ⇒ %s)','(const @)','(let V = @ 1u64; K)'),
'comp':('(uint64 ⇒ %s)','(comp (idn 1) (const @))','(run 1 (fun g { let V = g 1u64; K }) @)'),
'flip':('((%s ⇒ uint64 ⇒ uint64) ⇒ uint64 ⇒ uint64)','(fun k i { flip k i @ })','(@ (fun V z { K }) 2u64)'),
'st':('(st⟨%s⟩)','(same @)','(let z = force @; let y = force z.tl; let V = y.hd; K)'),
'llz':('(lazy⟨lazy⟨%s⟩⟩)','lazy { lazy { @ } }','(let z = force @; let V = force z; K)'),
}
def subst(q,V,K): return re.sub(r'\bK\b',lambda _:K,re.sub(r'\bV\b',V,q))
RB='update t { x = t.x, y = t.y + 150u64 }'
BASE={
'part':('d','{ c = { x = s, y = s + 1u64 }, z = 1u64 }','let c = bumph 1 t.c; update t { c = c, z = t.z }','t.c.x + t.c.y + t.z',
  'r','t.c',RB,'t.x + t.y'),
'whole':('r','{ x = s, y = s + 1u64 }',RB,'t.x + t.y',
  'd','{ c = t, z = s }','let c = bump 1 t.c; update t { c = c, z = t.z }','t.c.x + t.c.y + t.z'),
'r':('r','{ x = s, y = s + 1u64 }',
 'update t { x = t.x, y = t.y + 150u64 }','t.x + t.y'),
'c':('c','B[{ p = s, q = s + 1u64 }]',
 'case t { A → t | B[b] → update t (B[{ p = b.p, q = b.q + 150u64 }]) }','case t { A → 0u64 | B[b] → b.p + b.q }'),
'arr':('array⟨uint64,uint64⟩','(array_make 0u64 5u64 (s + s))',
 'if inside t 1u64 { UPD t 1u64 150u64 } else { t }','if inside t 1u64 { array_get t 1u64 } else { 0u64 }'),
}
def gen(seed,maxw):
  r=random.Random(seed); base=r.choice(list(BASE)); b=BASE[base]; T,mk,upd,val=b[:4]; H,start,updh,valh=b[4:] if len(b)>4 else (T,'t',upd,val)
  def fns(s,T,upd,val): return f'''val rec bump{s} : nat ⇒ {T} ⇒ {T} = fun i t {{ case i {{ S[i] → bump{s} i t | 0 → {upd} }} }}
val rec value{s} : nat ⇒ {T} ⇒ uint64 = fun i t {{ case i {{ S[i] → value{s} i t | 0 → {val} }} }}
'''
  defs=[fns('',T,upd,val),fns('h',H,updh,valh)]
  if base=='part': defs.reverse()
  out=PRE+''.join(defs)+'close long value valueh idn run\n'
  ws=[r.choice(list(W)) for _ in range(r.randrange(1,maxw+1))]
  ts=[H]
  for w in ws: y=W[w][0]; ts.append(y(ts[-1]) if callable(y) else y%ts[-1])
  wraps=[]; reads=[]
  # each way to hide or to read is inlined, a function, or a recursive function
  for i,w in enumerate(ws):
    a,b=ts[i],ts[i+1]; e=W[w][1]; m=r.randrange(3)
    if m==0: wraps.append(lambda v,e=e:e.replace('@',v))
    elif m==1:
      out+=f'val w{i} : {a} ⇒ {b} = fun a0 {{ {e.replace("@","a0")} }}\n'
      wraps.append(lambda v,i=i:f'(w{i} {v})')
    else:
      out+=f'val rec w{i} : nat ⇒ {a} ⇒ {b} = fun m a0 {{ case m {{ S[m] → w{i} m a0 | 0 → {e.replace("@","a0")} }} }}\n'
      wraps.append(lambda v,i=i:f'(w{i} 1 {v})')
    m=r.randrange(3); q=W[w][2]
    if m==0: reads.append(lambda v,K,x,q=q:subst(q.replace('@',v),x,K))
    else:
      body=subst(q.replace('@','a0'),'v0','k0 v0'); K0=f'({a} ⇒ uint64) ⇒ uint64'
      if m==1: out+=f'val r{i} : {b} ⇒ {K0} = fun a0 k0 {{ {body} }}\n'; c=''
      else: out+=f'val rec r{i} : nat ⇒ {b} ⇒ {K0} = fun m a0 k0 {{ case m {{ S[m] → r{i} m a0 k0 | 0 → {body} }} }}\n'; c='1 '
      reads.append(lambda v,K,x,i=i,c=c:f'(r{i} {c}{v} (fun {x} {{ {K} }}))')
  n=len(ws); lets=f'let t : {T} = {mk}; '; v='t'
  if start!='t': lets+=f'let p : {H} = {start}; '; v='p'
  for i in range(n):
    lets+=f'let h{i} : {ts[i+1]} = {wraps[i](v)}; '; v=f'h{i}'
  k=[0]
  def read(leaf):
    k[0]+=1; vs=[f'v{k[0]}x{i}' for i in range(n)]+[v]; e=leaf(vs[0])
    for i in range(n): e=reads[i](vs[i+1],e,vs[i])
    return e
  value=lambda x:f'value 1 {x}'
  hvalue=lambda x:f'valueh 1 {x}'
  change=lambda x:f'let u = bumph 1 {x}; valueh 1 u + valueh 1 u'
  mode=r.choice(['after','hidden','both','before','call'])
  after=lambda:f'let u = bump 1 t; say (value 1 u); say {read(hvalue)}; say (value 1 u)'
  if mode=='after':    body=after()
  elif mode=='hidden': body=f'let a = {read(change)}; say a; say (value 1 t); say a'
  elif mode=='both':   body=f'let a = {read(change)}; say a; let b = {read(hvalue)}; say b; say (a + b)'
  elif mode=='before': body=f'let b = {read(hvalue)}; say b; say b; let u = bump 1 t; say (value 1 u); say (value 1 u)'
  else:
    out+=f'val rec g : nat ⇒ {ts[-1]} ⇒ {T} ⇒ {{}} = fun i {v} t {{ case i {{ S[i] → g i {v} t | 0 → {after()} }} }}\n'
    body=f'g 1 {v} t'
  out+=f'val f : uint64 ⇒ {{}} = fun s {{ {lets}{body}; print "\\n" }}\nval main : {{}} = f (long 18 3u64)\n'
  return out,(base,mode,ws)
def plain(p): return re.sub(r'update \w+ ','',p).replace('UPD','array_set')
def upd(p): return p.replace('UPD','array_update')
def run(exe,txt,f):
  d=os.getcwd()+'/bench/'+f
  open(d+'.pml','w').write(txt)
  try:
    q=subprocess.run([exe,'--quiet','--constants','0','-O1','-c',d+'.pml','-o',d+'.exe'],capture_output=True,text=True,timeout=60)
    log=re.sub(r'\x1b\[[0-9;]*m','',q.stdout+q.stderr)
    if not os.path.exists(d+'.exe'): return ('refused' if 'no update' in log else 'error',log)
    o=[]
    for e in ({},{'PML_GC':'stress'}):
      q=subprocess.run([d+'.exe'],capture_output=True,text=True,timeout=20,env={**os.environ,**e}); o.append((q.returncode,q.stdout))
    return ('ran',o)
  except subprocess.TimeoutExpired: return ('timeout','')
  finally:
    for e in ('.pml','.pmi','.mem','.exe'):
      if os.path.exists(d+e): os.remove(d+e)
if __name__=='__main__':
  exe='_build/default/src/pml.exe'; a,b,mw=map(int,sys.argv[1:4]); st={}; errs={}
  for s in range(a,b):
    p,info=gen(s,mw); f=f'al{s}'
    r=run(exe,upd(p),f); k=r[0]
    if k=='ran':
      q=run(exe,plain(p),f); k='ok' if q==r else 'WRONG'
      if k=='WRONG':
        print('WRONG',s,info,r,q,flush=True); open(f'bench/hidden{s}.pml','w').write(upd(p))
    if k in('error','timeout'):
      m=[l for l in r[1].split('\n') if 'ERR' in l]
      key=re.sub(r'\d+','#',m[-1][:60]) if m else k
      if key not in errs: print(k,s,info,' | '.join(m[:5])[:500],flush=True)
      errs[key]=errs.get(key,0)+1
    kk=(k,'before' if info[1]=='before' else 'after'); st[kk]=st.get(kk,0)+1
  print(st,errs)
  sys.exit(any(k[0]=='WRONG' for k in st))
