"""Two routes to strictness at a branch, finite-field verification."""
from itertools import product
from collections import defaultdict,Counter
from math import comb
from functools import lru_cache
import csv,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'finite'))
from extensions import field

@lru_cache(None)
def arrangement(p,m):
    # RREF of the span, aggregate inclusion-exclusion over all subsets.
    if m==0:return [1]
    Q={():1}
    for tail in product((1,p-1),repeat=m-1):
        row=(1,)+tail
        new=defaultdict(int)
        for basis,w in Q.items():
            v=list(row)
            for i,r in basis:
                if v[i]:v=[(a-v[i]*b)%p for a,b in zip(v,r)]
            if not any(v):continue
            j=next(i for i,a in enumerate(v) if a)
            u=pow(v[j],-1,p);v=tuple(a*u%p for a in v)
            a=[(j,v)]
            for i,r in basis:
                a.append((i,tuple((x-r[j]*y)%p for x,y in zip(r,v)) if r[j] else r))
            new[basis]+=w
            new[tuple(sorted(a))]-=w
        Q={b:w for b,w in new.items() if w}
    return [0]+[-sum(w for b,w in Q.items() if len(b)==i) for i in range(1,m+1)]

def stir(n,k):
    if n==0:return int(k==0)
    if k<=0:return 0
    return stir(n-1,k-1)+k*stir(n-1,k)

def prob_poly(p,l):
    F=[0]*(l+1)
    for i in range(l+1):
        for j,a in enumerate(arrangement(p,i)):
            for k,b in enumerate(arrangement(p,l-i)):
                F[j+k]+=comb(l,i)*a*b
    assert all(x%2**l==0 for x in F)
    F=[x//2**l for x in F]
    assert F[:4]==[0,1,0,stir(l,4)][:l+1] and sum(F)==1
    return F

def direct(p,f,m):
    # Work in k[s]/(s^2-eta), with independent and uniform square inputs in k.
    q=p**f
    _,A,D,N,M,I,R,eta=field(p,f)
    roots=[(R[x],0) if R[x] is not None else (0,R[M[x][I[eta]]]) for x in range(q)]
    assert all(A[M[x][x]][M[eta][M[y][y]]]==z and M[x][y]==0 for z,(x,y) in enumerate(roots))
    counts=[0]*(m+1)
    def rec(lo,depth,S,weight,mult):
        if (0,0) in S:counts[depth]+=weight
        if depth==m:return
        for i in range(lo,q):
            j=mult+1 if i==lo else 1
            assert weight*(depth+1)%j==0
            x,y=roots[i]
            T={(A[a][x],A[b][y]) for a,b in S}|{(D[a][x],D[b][y]) for a,b in S}
            rec(i,depth+1,T,weight*(depth+1)//j,j)
    rec(0,0,{(0,0)},1,0)
    return counts

rows=0;total=0
with open("branch_mass.csv","w",newline="") as out:
    w=csv.writer(out);w.writerow(["p","f","q","l","strict","total","coefficients_ascending"])
    for p,f,m in [(3,1,6),(3,2,6),(3,3,4),(5,1,6),(5,2,4),(7,1,5),(11,1,5),(13,1,5),(17,1,5),(19,1,5)]:
        q=p**f
        v=direct(p,f,m)
        for l in range(1,m+1):
            F=prob_poly(p,l)
            assert v[l]==sum(y*q**(l-i) for i,y in enumerate(F)),(p,f,l,v,F)
            w.writerow([p,f,q,l,v[l],q**l,' '.join(map(str,F))]);rows+=1;total+=q**l
        print('q',q,'l<=',m,'direct counts',v[1:],'last polynomial',F,flush=True)
print('OK, rows',rows,'weighted tuples',total)
