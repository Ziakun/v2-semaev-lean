"""Ternary incidence on distinct residual abscissas via the collinearity matrix.
Compute elementary divisor orders by elimination over Z/p^16.
"""
from itertools import combinations, product
from collections import Counter


def valuation(a,p):
    if not a: return 10**6
    h=0
    while a%p==0: h+=1; a//=p
    return h


def smith(m,p):
    d=p**16
    piv=[]
    while m:
        v,i,j=min((valuation(t%d,p),i,j) for i,row in enumerate(m) for j,t in enumerate(row))
        assert v < 16
        piv.append(v)
        m[0],m[i]=m[i],m[0]
        for row in m:row[0],row[j]=row[j],row[0]
        u=pow(m[0][0]//(p**v),-1,d)
        r=m[0][1:]
        m=[[(a-u*(row[0]//(p**v))*b)%d for a,b in zip(row[1:],r)] for row in m[1:]]
    assert piv==sorted(piv)
    return piv


def check(x,a,b,p):
    # Universal line determinant on three distinct fibres, basis y^S, S a subset.
    X,Y,Z=x
    rhs=[t**3+a*t+b for t in x]
    S=(X*Y+Y*Z+X*Z-a)**2-4*(X+Y+Z)*(X*Y*Z+b)
    if not S:return
    m=[[0]*8 for _ in range(8)]
    for j in range(8):
        for i,c in enumerate((Y-Z,Z-X,X-Y)):
            m[j^(1<<i)][j]=c*(rhs[i] if j&(1<<i) else 1)
    e=smith(m,p)
    assert sum(e)==2*valuation(S,p)
    l=sum(not y%p for y in rhs)
    # Represent y as 0, two roots in F_p or two multiples of sqrt(nonresidue).
    ns=next(i for i in range(2,p) if pow(i,(p-1)//2,p)==p-1)
    roots=[[(0,0)] if y%p==0 else [(t,0) for t in range(1,p) if (t*t-y)%p==0]+
           [(0,t) for t in range(1,p) if (ns*t*t-y)%p==0] for y in rhs]
    R=sum(all(((Y-Z)*u[i]+(Z-X)*v[i]+(X-Y)*w[i])%p==0 for i in (0,1))
          for u,v,w in product(*roots))
    assert sum(t>0 for t in e)==R*[1,1,2,3][l]
    if l<3:assert (sum(e)==R*2**max(0,l-1))==(max(e)<=1)
    return l,R,tuple(t for t in e if t)


stats=Counter()
for p in (5,7,11,13):
    for a,b in product(range(p),repeat=2):
        if (4*a**3+27*b*b)%p==0:continue
        for x in combinations(range(p),3):
            X,Y,Z=x
            w=check((X+p,Y,Z),a,b,p)
            if w is not None:stats[w]+=1
print("matrices",sum(stats.values()),"positive",sum(t for (l,r,e),t in stats.items() if r))
for b,c in sorted(stats.items()):
    if b[1]:print(b,c)
assert all(any(l==i and r for l,r,e in stats) for i in [0,1,3])
print('PASS')
