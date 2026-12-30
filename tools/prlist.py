#!/usr/bin/env python3
"""Write PRS.md on the standard output: the open pull requests in the order to merge them, with the
verdicts of tools/reviews.txt."""
import json,os,subprocess
root=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# number | ok, look or wrong | comment
reviews={}
for l in open(os.path.join(root,'tools/reviews.txt')):
    if l.strip() and l[0]!='#':
        n,v,c=[x.strip() for x in l.split('|',2)]; reviews[int(n)]=(v,c)
names={'ok':'✅ merge','look':'👀 look first','wrong':'❌ to correct'}
def api(u): return json.loads(subprocess.run(['gh','api',u],capture_output=True,text=True,check=True).stdout)
p=[]
while len(p)%100==0 and (not p or l):
    l=api(f'repos/craff/pml/pulls?state=open&per_page=100&page={len(p)//100+1}'); p+=l
by={}
for x in p: by.setdefault(x['base']['ref'],[]).append(x)
heads={x['head']['ref']:x['number'] for x in p}
out=["# PRs to review","","In this order. Each one only shows its own changes, compared to its base.","","The reviews are made by an independent agent: ✅ you can merge, 👀 look at the point below before you merge, ❌ I correct it first. Without a mark, it is not reviewed yet.","",
"| | PR | Review | Title | Base | Lines |","|---|---|---|---|---|---|"]
n=0
def go(ref):
    global n
    l=by.get(ref,[])
    # the short side branches first
    def size(r): return sum(1+size(x['head']['ref']) for x in by.get(r,[]))
    for x in sorted(l,key=lambda x:(size(x['head']['ref']),x['number'])):
        n+=1; d=api(f"repos/craff/pml/pulls/{x['number']}")
        b=f"#{heads[ref]}" if ref in heads else ''
        base=f"`{ref}`"+(f" ({b})" if b else '')
        out.append(f"| {n} | [#{x['number']}]({x['html_url']}) | {names.get(reviews.get(x['number'],('',''))[0],'')} | {x['title']} | {base} | +{d['additions']} −{d['deletions']} |")
        go(x['head']['ref'])
for r in sorted(set(by)-set(heads)): go(r)
print("\n".join(out)); assert n==len(p)
seen=[k for k in sorted(reviews) if k in heads.values()]
if seen:
    print("\n## Reviews\n")
    for k in seen: print(f"- **#{k}** {names[reviews[k][0]]}: {reviews[k][1]}")
def allprs():
    r=[];q=1
    while True:
        l=api(f'repos/craff/pml/pulls?state=all&per_page=100&page={q}'); r+=l; q+=1
        if len(l)<100: return r
sh=lambda *a: subprocess.run(a,capture_output=True,text=True,cwd=root).stdout
sh('git','fetch','-q','-p')
prs=allprs(); used=set(heads)|set(by)|{'master','latest'}
merged,dead,nopr=[],[],[]
for l in sh('git','ls-remote','--heads','origin').splitlines():
    b=l.split('refs/heads/')[1]
    if b in used: continue
    ps=[x for x in prs if x['head']['ref']==b]
    inside=sh('git','rev-list','--count',f'origin/master..origin/{b}').strip()=='0'
    (merged if ps and inside else dead if ps else nopr).append(b)
def cmd(l): return "```sh\ngit push origin --delete \\\n  "+" \\\n  ".join(sorted(l))+"\n```"
print("\n## Branches to delete\n\nNo open PR uses them. Then `git fetch --prune` removes the local copies of their names.")
if merged: print("\nMerged in master:\n\n"+cmd(merged))
if dead: print("\nDead: their PR was closed without a merge.\n\n"+cmd(dead))
if nopr: print("\nWithout a PR, so not in these commands: "+", ".join(f"`{b}`" for b in sorted(nopr))+".")

print("""
## Local branches

The ones that are not on GitHub:

```sh
git fetch --prune
comm -23 <(git for-each-ref --format='%(refname:lstrip=2)' refs/heads | sort) \\
         <(git for-each-ref --format='%(refname:lstrip=3)' refs/remotes/origin | sort)
```

To delete them, add `| xargs git branch -d` from an up-to-date `master`. Git keeps the ones
that are not merged; `git branch -D NAME` deletes one of them anyway.""")
