"""Independent finite verification of the cyclic example and the sharp count."""
from math import comb
from itertools import product, combinations_with_replacement
from collections import Counter


def add(P, Q, modulus, a):
    if P is None: return Q
    if Q is None: return P
    x,y = P
    u,v = Q
    if x == u and (y+v)%modulus == 0: return None
    if P == Q:
        s = (3*x*x+a)*pow(2*y,-1,modulus)
    else:
        s = (v-y)*pow(u-x,-1,modulus)
    z = (s*s-x-u)%modulus
    return z,(s*(x-z)-y)%modulus


def check_model():
    pts = [(x,y) for x in range(5) for y in range(5) if not (y*y-x**3+2*x-2)%5]
    assert pts == [(1,1),(1,4),(2,1),(2,4)]
    P = (1,1)
    B = add(P,P,125,-2)
    assert B == (92,16)
    assert add(B,P,25,-2) == (7,9)
    assert add(B,B,125,-2) == (91,4)
    print('model and lifts OK')


def shift(f, v):
    d = len(f)
    return [f[(j+v)%d]+f[(j-v)%d] for j in range(d)]


def zero_pairs(a, d):
    f = [1]+[0]*(d-1)
    for v in a: f = shift(f,v)
    assert sum(f)==2**len(a) and f[0]%2==0
    return f[0]//2


def inspect(p,n):
    d = p*p
    seen = 0
    low = 2**n
    def visit(pos,left,f):
        nonlocal seen,low
        if pos==p-1:
            for _ in range(left): f = shift(f,1+p*pos)
            assert sum(f)==2**n and f[0]%2==0
            low = min(low,f[0]//2)
            seen += 1
            return
        for count in range(left+1):
            visit(pos+1,left-count,f)
            if count<left: f = shift(f,1+p*pos)
    visit(0,n,[1]+[0]*(d-1))
    assert seen == comb(n+p-1,p-1)
    assert (low>0) == (n>=(d if n%2 else d-p+2))
    a = [1]*(n-1)+[1 if n%2 else 1-p]
    m = sum(comb(n,j) for j in range(n+1) if (n-2*j)%p==0)//2
    assert zero_pairs(a,p)==m
    assert zero_pairs(a,d)==low and zero_pairs(a,p**3)==0
    print('p n multisets J1 minJ2 minV', p,n,seen,m,low,m+low)
    return m,low


def count_bound():
    # Brute force on small cyclic and noncyclic groups. Count zero subsets
    # among multisets of nonzero elements whose total is zero.
    for a,b in [(1,3),(1,4),(1,5),(1,6),(1,7),(1,9),(2,2),(2,4),(3,3)]:
        el = list(product(range(a),range(b)))[1:]
        z = (0,0)
        def plus(u,v):return ((u[0]+v[0])%a,(u[1]+v[1])%b)
        tests = 0
        for s in range(2,10):
            bound = (2**s-2)//3 if s%2 else 2**(s-1)
            mx = 0
            for us in combinations_with_replacement(el,s):
                t = z
                for v in us:t=plus(t,v)
                if t!=z:continue
                f = Counter([z])
                for v in us:f += Counter({plus(u,v):m for u,m in f.items()})
                tests += 1
                mx = max(mx,f[z])
            assert mx<=bound
            if (a*b)%(3 if s%2 else 2)==0:assert mx==bound
        print('C%d x C%d zero-sum multisets'%(a,b),tests)
    for p,d in ((7,4),(11,3)):
        points = [(x,y) for x,y in product(range(p),repeat=2) if y and not (y*y-x**3+x)%p]
        assert any(add(P,P,p,-1) is not None and
                   (add(P,P,p,-1)[1]==0 if d==4 else add(add(P,P,p,-1),P,p,-1) is None)
                   for P in points)
    print('sharpness models OK')


check_model()
for n in range(3,10):inspect(3,n)
for n,m,d in [(20,0,0),(21,0,0),(22,427351,1),(23,826045,0),(24,1698458,23),(25,3321891,1)]:
    u,v = inspect(5,n)
    assert (not m or m==u) and v==d
count_bound()
print('PASS')
