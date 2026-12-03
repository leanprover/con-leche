#!/usr/bin/env python3
"""corner_ctor_beta_recfield (task #643): an ordinary field whose DECLARED
domain mentions a recursive field inside a beta-redex.

Recipe.  Export (scripts/export-fixture.sh, as a temporary source under
tests/e2e/src/, `--#export T.rec`)

    inductive T : Type where
      | z : T
      | c (r : T) (n : Prop) : T

then run this script on the raw stream:

    scripts/mk_ctor_beta_recfield.py raw.ndjson tests/e2e/corner_ctor_beta_recfield.ndjson

It replaces the domain `Prop` of `n` by `(fun _ : T => Prop) r` in
`T.c`'s type, in the `c` minor of `T.rec` and in the `c` rule's lambda
binder, i.e. the declaration official would export for
`c (r : T) (n : (fun _ : T => Prop) r)` had the elaborator not
beta-reduced it.  The positivity walk whnfs the domain to `Prop`, so
`n` is an ordinary field; official whnfs too: verdict 0.  The source is
not kept under tests/e2e/src/, where the export script would overwrite
the forged stream.
"""
import json,sys
src,dst=sys.argv[1],sys.argv[2]
L=[json.loads(l) for l in open(src)]
EREF={'type','body','fn','arg','value','rhs','struct'}
exprs={d['ie']:d for d in L if 'ie' in d}
nxt=max(exprs)+1
lam={'ie':nxt,'lam':{'binderInfo':'default','body':2,'name':0,'type':1}}
app={'ie':nxt+1,'app':{'arg':7,'fn':nxt}}
exprs[nxt]=lam; exprs[nxt+1]=app
for i in (3,20,38):
    k=[x for x in exprs[i] if x!='ie'][0]
    assert exprs[i][k]['type']==2; exprs[i][k]['type']=nxt+1
def deps(d):
    k=[x for x in d if x!='ie'][0]; v=d[k]
    return [v[f] for f in ('type','body','fn','arg','value','struct') if isinstance(v,dict) and f in v and isinstance(v[f],int)]
order=[];seen=set()
def visit(i):
    if i in seen: return
    seen.add(i)
    for j in deps(exprs[i]): visit(j)
    order.append(i)
for i in sorted(exprs): visit(i)
new={o:n for n,o in enumerate(order)}
def rn(d):
    d=json.loads(json.dumps(d)); k=[x for x in d if x!='ie'][0]; v=d[k]
    for f in ('type','body','fn','arg','value','struct'):
        if isinstance(v,dict) and f in v and isinstance(v[f],int): v[f]=new[v[f]]
    d['ie']=new[d['ie']]; return d
out=[d for d in L if 'meta' in d or 'in' in d or 'il' in d]
out+=[rn(exprs[o]) for o in order]
for d in L:
    if 'ie' in d or 'meta' in d or 'in' in d or 'il' in d: continue
    if 'inductive' in d:
        ind=d['inductive']
        for c in ind['ctors']: c['type']=new[c['type']]
        for r in ind['recs']:
            r['type']=new[r['type']]
            for ru in r['rules']: ru['rhs']=new[ru['rhs']]
        for t in ind['types']: t['type']=new[t['type']]
    out.append(d)
with open(dst,'w') as f:
    for d in out: f.write(json.dumps(d,separators=(',',':'),sort_keys=True)+'\n')
