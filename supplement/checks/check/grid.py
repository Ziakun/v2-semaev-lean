"""Audit of the sharp inequality and its first-layer equality criterion.
Covers canonical integral representatives; uses exact integers and nominal
Sylvester matrices. It reads no saved data and does not import other audits.
"""
from itertools import combinations_with_replacement as choose, product
from math import factorial,prod
from collections import Counter
from functools import lru_cache
if not __debug__:raise RuntimeError('Enable assertions')
def det(a):
    n=len(a);sgn=prev=1
    for j in range(n-1):
        if not a[j][j]:
            i=next((i for i in range(j+1,n) if a[i][j]),None)
            if i is None:return 0
            a[i],a[j]=a[j],a[i];sgn=-sgn
        r=a[j]
        for i in range(j+1,n):
            t=a[i];h=t[j]
            for c in range(j+1,n):
                z=t[c]*r[j]-r[c]*h
                assert z%prev==0
                t[c]=z//prev
        prev=r[j]
    return sgn*a[-1][-1]
def resultant(f,g):
    m,n=len(f)-1,len(g)-1
    return det([[0]*i+list(f)+[0]*(n-i-1) for i in range(n)]+
               [[0]*i+list(g)+[0]*(m-i-1) for i in range(m)])
def grid(p,b,a,c,counts,cells):
    def g(x):return x**3+b*x*x+a*x+c
    def der(x):return 3*x*x+2*b*x+a
    if any(g(x)%p==0 and der(x)%p==0 for x in range(p)):return False
    roots={x:tuple((x,y) for y in range(p) if (g(x)-y*y)%p==0) for x in range(p)}
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P;u,v=Q
        if x==u:
            if (y+v)%p==0:return None
            m=der(x)*pow(2*y,-1,p)%p
        else:m=(v-y)*pow(u-x,-1,p)%p
        w=(m*m-b-x-u)%p
        return (w,(m*(x-w)-y)%p)
    @lru_cache(None)
    def sums(xs):
        if not xs:return {None:1}
        z=Counter()
        for P,t in sums(xs[:-1]).items():
            for Q in roots[xs[-1]]:z[add(P,Q)]+=t
        return z
    eta=next(t for t in range(2,p) if pow(t,(p-1)//2,p)==p-1)
    square={j*j%p:j for j in range(p)}
    def strict(xs):
        possible={(0,0)}
        for x in xs:
            if g(x)%p:continue
            w=g(x)//p*pow(der(x),-2,p)%p
            i,j=(square[w],0) if w in square else (0,square[w*pow(eta,-1,p)%p])
            possible={((u+s*i)%p,(v+s*j)%p) for s in [-1,1] for u,v in possible}
        return (0,0) in possible
    @lru_cache(None)
    def tri(x,y):
        return ((x-y)**2,2*(x*y-a)*(x+y)-4*((x+y+b)*x*y+c),
                (x*y-a)**2-4*(x+y+b)*c)
    @lru_cache(None)
    def four(x,y,z):
        vals=[resultant(tri(x,y),tri(z,t)) for t in range(6)]
        coeff=[]
        for j in range(4,-1,-1):
            diff=vals
            for _ in range(j):diff=[s-r for r,s in zip(diff,diff[1:])]
            assert diff[0]%factorial(j)==0
            w=diff[0]//factorial(j);coeff.append(w)
            vals=[v-w*t**j for t,v in enumerate(vals)]
        assert not any(vals)
        return tuple(coeff)
    for n in (3,4,5):
        for xs in choose(range(p),n):
            x,y,z=xs[:3];u,v,w=tri(x,y)
            N=u*z*z+v*z+w if n==3 else resultant(tri(x,y) if n==4 else four(x,y,z),tri(*xs[-2:]))
            R=0 if any(not roots[t] for t in xs) else sums(xs).get(None,0)
            k=sum(len(roots[t])==1 for t in xs)
            weight=factorial(n)//prod(factorial(j) for j in Counter(xs).values())
            if R:
                assert k!=n-1
                if k<n:assert R%2==0
                else:assert R==1
            cells[(n,k)]['multisets']+=1
            counts['multisets']+=1;counts['ordered']+=weight
            if N==0:
                counts['exact_zero']+=weight
                if R and k:assert strict(xs)
                continue
            d=0
            while N%p==0:d+=1;N//=p
            scale=2**max(1,k)*R
            assert scale<=4*d,(p,b,a,c,xs,scale,d)
            if R:
                tag='equality' if scale==4*d else 'strict'
                counts[tag]+=weight;cells[(n,k)][tag]+=weight
                if k:
                    assert strict(xs)==(tag=='strict'),(p,b,a,c,xs,scale,d)
                    counts['leading_layer']+=weight
            else:counts['R_zero']+=weight
    return True
total=Counter();cells={(n,k):Counter() for n in (3,4,5) for k in range(n+1)}
for p in (3,5,7,11):
    counts=Counter()
    for b,a,c in product(range(p) if p==3 else [0],range(p),range(p)):
        counts['models']+=int(grid(p,b,a,c,counts,cells))
    assert counts['ordered']==counts['models']*sum(p**n for n in (3,4,5))
    assert counts['ordered']==sum(counts[t] for t in ['R_zero','exact_zero','equality','strict'])
    print(p,dict(sorted(counts.items())),flush=True)
    total.update(counts)
for k,v in cells.items():print('n,k',k,dict(sorted(v.items())))
print('PASS',dict(sorted(total.items())))
