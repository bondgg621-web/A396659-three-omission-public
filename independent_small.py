import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
 from analytic_audit import rows, arcs, target, det_ratio, contribution, n
from itertools import permutations,product,combinations
from math import factorial
from fractions import Fraction

def canon(A):
 vs=sorted(set(sum(([u,v] for u,v in A),[]))-{0})
 return min(tuple(sorted((d[u],d[v]) for u,v in A)) for p in permutations(range(1,len(vs)+1)) for d in [{0:0,**dict(zip(vs,p))}])

def direct_tree(N,A,t):
 av=set(A); other=[v for v in range(N) if v!=t]
 choices=[[w for w in range(N) if w!=v and (v,w) not in av] for v in other]
 result=0
 for p in product(*choices):
  nxt=dict(zip(other,p)); ok=True
  for v in other:
   seen=set()
   while v!=t:
    if v in seen:ok=False;break
    seen.add(v); v=nxt[v]
   if not ok:break
  result+=ok
 return result

types={canon(arcs(rep)):(s,r,m) for s,rep,r,m,_ in rows}
assert len(types)==22
for N in range(3,6):
 total=0; count={}
 for A in combinations(product(range(N),repeat=2),3):
  delta=[sum(a==v for a,b in A)-sum(b==v for a,b in A) for v in range(N)]
  if not any(delta): t=0
  elif delta[0]==-1 and sorted(delta)==[-1]+[0]*(N-2)+[1]: t=delta.index(1)
  else:continue
  typ=canon(A); assert typ in types; count[typ]=count.get(typ,0)+1
  d=[N-sum(a==v for a,b in A) for v in range(N)]
  tree=direct_tree(N,A,t)
  total+=tree*d[t]*factorial(d[t])*__import__('math').prod(factorial(d[v]-1) for v in range(N) if v!=t)
 for typ,(s,r,m) in types.items():
  from math import comb
  assert count.get(typ,0)==comb(N-1,r)*m,(N,s,count.get(typ,0),comb(N-1,r)*m)
 expected=Fraction(4*N**3-17*N**2+25*N-13,N*N*(N-1))*factorial(N)**N
 assert total==expected
 print(N, len(count), sum(count.values()), total)
