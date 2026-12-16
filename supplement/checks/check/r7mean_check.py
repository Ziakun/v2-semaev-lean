"""Independent verification of Theorem 10.4, via the full residual dual.
Python 3.9+, no third-party packages. Usage python3 r7mean_check.py PATH_TO_AUDIT.
The unconditional calculation imports no R6 formula for the means. The extension
field reference values, used only for comparison, are computed from R6 at the end.
"""
import sys,csv
from fractions import Fraction as Q
from pathlib import Path
from math import comb
from functools import lru_cache

N = 8
def raw(items):
    """Power sums, indices 0..N, with integer multiplicity."""
    out = [0]*(N+1)
    for value,multiplicity in items:
        for d in range(N+1):
            out[d] += multiplicity
            multiplicity *= value
    return out

def joint(a,b):
    """Power sums of x+y under the product of two counting measures."""
    return [sum(comb(d,i)*a[i]*b[d-i] for i in range(d+1)) for d in range(N+1)]

@lru_cache(maxsize=8192)
def axis(q,u,m,t,ram,ht):
    """One kernel direction, including the side's residue-dual lottery if the character on H is trivial.
    m=0 on ramified axes. ht indicates triviality on H. Return raw moments of
    the integer obtained by clearing 2q * scale from this axis of the multiplier.
    """
    r=max(0,2*(t//2)-1)
    scale = 2*(q+1)*q**r
    layers = t//2 if ram else (t-1)//2
    w=q if ram else 1
    k=m//u if (ht and not ram) else 1
    items=[]
    for c in range(layers+1):
        mc=q**c-q**(c-1) if c else 1
        f=-q**(r+1-2*c) if c else q**r
        z=2*(u*ht-1)*w*f
        if c==0 and ht and not ram:
            items += [(z+scale*(m-u),mc),(z-scale*u,(k-1)*mc)]
        else:
            items += [(z,mc*k)]
    return raw(items)

@lru_cache(maxsize=8192)
def ram_pair(q,u,t,ht):
    x=axis(q,u,0,t,1,ht)
    return joint(x,x)

def probabilities(q,trace,u,t):
    """E[Z_t^d] from the independent-dual construction for d=0,...,N."""
    a,b=q+1-trace,q+1+trace
    assert a%u==0 and b%u==0
    r=max(0,2*(t//2)-1)
    den=2*q*(2*(q+1))*q**r
    z=[0]*(N+1)
    for ht in (0,1):
        if not ht and u==1:continue
        count=1 if ht else (u-1)*(a//u)*(b//u)
        x=axis(q,u,a,t,0,ht)
        y=axis(q,u,b,t,0,ht)
        moments=joint(joint(x,y),ram_pair(q,u,t,ht))
        for d,v in enumerate(moments):
            z[d]+=count*v
    assert z[0]==(a*b//u)*q**(2*(t-1))
    result=[Q(v,z[0]*den**d) for d,v in enumerate(z)]
    assert result[1]==0
    assert all(0<=v<=1 for v in result)
    return result

@lru_cache(maxsize=None)
def transform(q,D):
    """For sequences sum_{j=1}^D a_j q^{-j*r} return linear functionals for
    their infinite sum and the next (r=D) value from the first D terms.
    """
    p=[1]
    for j in range(1,D+1):
        p=[0]+[q**j*x for x in p]
        for i in range(len(p)-1):p[i]-=p[i+1]//q**j
    # P=prod(q^j Z-1). Let G=(1-P/P(1))/(1-Z).
    b=sum(p)
    g=[Q(sum(p[i+1:]),b) for i in range(D)]
    h=[Q(-x,p[-1]) for x in p[:-1]]
    for j in range(1,D+1):
        z=Q(1,q**j)
        assert sum(c*z**k for k,c in enumerate(g))==1/(1-z)
        assert sum(c*z**k for k,c in enumerate(h))==z**D
    return g,h

def all_means(q,t,u):
    table=[probabilities(q,t,u,i) for i in range(1,4*N+3)]
    assert all(x[d]>=y[d] for x,y in zip(table,table[1:]) for d in range(1,N+1))
    result={}
    for d in range(2,N+1):
        g,h=transform(q,2*d)
        total=0
        for b in range(2):
            v=[table[2*i+b][d] for i in range(2*d+1)]
            assert sum(c*x for c,x in zip(h,v))==v[-1]
            total+=sum(c*x for c,x in zip(g,v))
        result[d]=2**(d-2)*total
    # Independent identity V2=v(X-Y) for two Haar abscissas.
    assert result[2]==Q(1,q-1)
    assert q*q*(q-1)*result[3]==q*(q-1)+t*t+Q((u-1)*(u-2)*q*q,q*q+q+1)
    return result

def run(audit):
    assert sys.flags.optimize==0
    primary=0
    with open(audit/'global_mean.csv') as f:
        for row in csv.DictReader(f):
            q,t,u=map(int,(row['q'],row['abs_trace'],row['H']))
            vals=all_means(q,t,u)
            for d in range(3,N+1):
                assert vals[d]==Q(row['mean_'+str(d)]),(q,t,u,d)
            primary+=1
    print("prime field types",primary,"means matched",primary*(N-2),flush=True)
    # Read extension fields from the finite-field computation; compare
    # against R6's tuple formula, with its depth calculation memoised.
    sys.path.insert(0,str(audit))
    import global_mean
    ext=set()
    with open(audit/'finite/extension_permutations.csv') as f:
        for row in csv.DictReader(f):
            q,m,d=map(int,(row['q'],row['m'],row['u']))
            u=1 if m%2 else (2 if d%2 else 4)
            ext.add((q,abs(q+1-m),u))
    for q,t,u in sorted(ext):
        vals=all_means(q,t,u)
        for d in range(3,N+1):
            expected=global_mean.allmeans(q,q+1-t,q+1+t,u,d)
            assert vals[d]==expected,(q,t,u,d)
    print("extension fields",sorted({q for q,t,u in ext}))
    print("extension field types",len(ext),"means matched",len(ext)*(N-2))
    count=primary+len(ext)
    print("types total",count,"mean comparisons n=3..8",count*(N-2))
    print("independent n=2 check",count,"independent n=3 check",count)
    print("parity extrapolation checks",count*2*(N-1))
    print("OK")

if __name__=='__main__':
    default=Path(__file__).resolve().parent/'audit'
    if len(sys.argv)>1:default=Path(sys.argv[1]).resolve()
    run(default)
