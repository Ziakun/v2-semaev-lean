"""Direct residue-ring certificates for the cutoffs in R6, section 6.
No imports from the other checks.  Python 3.9 or later, assertions enabled.
We use O=(Z[t]/(t^2-D))[pi] with pi^e=p for f=2, or Z[pi] for f=1.
Reduction modulo pi^h is exact throughout.  All models have a branch at x=0.
"""
from math import comb
from functools import lru_cache
from collections import Counter

def test(p,f,e,H,counts):
    q=p**f
    r=(p-1)//2
    cap=e+(5 if H==2 else 3)
    h=cap+2
    mods=[p**((h-i+e-1)//e) for i in range(e)]
    D=next(i for i in range(2,p) if pow(i,r,p)==p-1)
    class A(tuple):
        def __new__(cls,x):
            if isinstance(x,A):return x
            if isinstance(x,int):x=[(x,0)]+[(0,0)]*(e-1)
            return tuple.__new__(cls,((a%m,b%m) for (a,b),m in zip(x,mods)))
        def __add__(x,y):
            if isinstance(y,int):y=A(y)
            return A([(a+c,b+d) for (a,b),(c,d) in zip(x,y)])
        __radd__=__add__
        def __neg__(x):return A([(-a,-b) for a,b in x])
        def __sub__(x,y):return x+-y
        def __rsub__(x,y):return -x+y
        def __mul__(x,y):
            if isinstance(y,int):return A([(a*y,b*y) for a,b in x])
            U=[0]*e;V=[0]*e
            for i,(a,b) in enumerate(x):
                if not (a or b):continue
                for j,(c,d) in enumerate(y):
                    if not (c or d):continue
                    t=i+j;k=1
                    if t>=e:t-=e;k=p
                    U[t]+=(a*c+D*b*d)*k;V[t]+=(a*d+b*c)*k
            return A(zip(U,V))
        __rmul__=__mul__
        def __pow__(x,n):
            if n<0:return x.inv()**-n
            z=A(1)
            while n:
                if n&1:z=z*x
                n//=2
                if n:x=x*x
            return z
        def inv(x):
            a,b=x[0];w=pow(a*a-D*b*b,-1,p)
            z=elt(a*w,-b*w);n=1
            while n<h:z=z*(2-z*x);n*=2
            assert x*z==A(1)
            return z
        def v(x):
            t=h
            for i,(a,b) in enumerate(x):
                for n in (a,b):
                    if n:
                        j=i
                        while not n%p:j+=e;n//=p
                        t=min(j,t)
            return t
        def bar(x):return elt(*x[0])
    def elt(a,b=0):return A([(a%p,b%p)]+[(0,0)]*(e-1))
    F=[elt(i,j) for j in range(q//p) for i in range(p) if i or j]
    pi=A([(0,0),(1,0)]+[(0,0)]*(e-2))
    assert pi**e==A(p)
    eta=next(x for x in F if (x**((q-1)//2)+1).v()>0)
    def hasse(c,d):
        return sum(comb(r,i)*comb(r-i,i)*c**(r-2*i)*d**i for i in range(r//2+1))
    def model():
        for c in [A(0)]+F:
            for d in F:
                B=c*c-4*d
                if not B.v() and ((B**((q-1)//2)-1).v()>0)==(H==4) and hasse(c,d).v()>0:
                    return c,d
        raise ValueError((p,f,e,H))
    c0,d=model()
    dC=sum((r-2*i)*comb(r,i)*comb(r-i,i)*c0**(r-2*i-1)*d**i for i in range((r-1)//2+1))
    assert dC.v()==0
    # Force one coefficient digit giving a chosen leading Hasse term.
    betas=[A(0),-A(1),-(eta**(-r))]
    powers={(x**r).bar() for x in F}
    betas+=[next(b for b in F if (-b.inv()).bar() not in powers)]
    plans=[(j,A(1)) for j in range(1,e-r)]+[(e-r,b) for b in betas]
    marked=set()
    for j,beta in plans:
        c=c0+pi**j*beta*dC.inv()
        C=hasse(c,d)
        assert (C-pi**j*beta).v()>j
        if H==4:
            u=next(x for x in F if (x*x+c*x+d).v()>0)
            for _ in range(h.bit_length()):u=u-(u*u+c*u+d)*(2*u+c).inv()
            v=-c-u
            assert u*v==d and (u-v).v()==0
            def shift(x,t):return t+(3*t*t+2*c*t+d)*(x-t).inv()
        s0=j+r
        higher=0
        for u0 in F:
            s=pi*u0
            deep=s0==e and (1+beta*(u0*d.inv())**r).v()>0
            higher+=int(deep)
            y2=s*(s*s+c*s+d)
            Q=4*y2
            @lru_cache(None)
            def w(n):
                # Division polynomial divided by 2y for even n only.
                if n==0:return A(0)
                if n in (1,2):return A(1)
                if n==3:return 3*s**4+4*c*s**3+6*d*s**2-d*d
                if n==4:return 2*s**6+4*c*s**5+10*d*s**4-10*d*d*s**2-4*c*d*d*s-2*d**3
                m=n//2
                if n%2==0:return w(m)*(w(m+2)*w(m-1)**2-w(m-2)*w(m+1)**2)
                a=w(m+2)*w(m)**3;b=w(m-1)*w(m+1)**3
                return a-b*Q**2 if m%2 else a*Q**2-b
            def X(n):
                assert n%2 and n>0
                return s-Q*w(n-1)*w(n+1)*w(n).inv()**2
            def cubic(x,y,z):
                return (x*y+y*z+x*z-d)**2-4*(x+y+z+c)*x*y*z
            def quadratic(x,y):
                return (x-y)**2,-2*(x*y*(x+y)+2*c*x*y+d*(x+y)),(x*y-d)**2
            def quartic(x,y,z,t):
                a,b,C0=quadratic(x,y);k,l,m=quadratic(z,t)
                return (a*m-C0*k)**2-(a*l-b*k)*(b*m-C0*l)
            if H==2:
                n=min(range(1,p,2),key=lambda t:abs(2*t-p))
                z=2*p-3*n
                b=X(n);other=X(z)
                diff=(X(3*n)-other).v()
                val=quartic(b,b,b,other).v()
                assert (b-other).v()==1
                assert val==min(h,3+diff)
                assert min(cap,val)==s0+4+int(deep)
                counts['S4']+=1
            else:
                # Branch T_0, T_u, T_v.  The chosen lifts are
                # T_0+V, T_u+[p-2]V, T_v+V.
                b=shift(X(p-2),v);other=shift(s,u)
                val=cubic(s,b,other).v()
                assert min(cap,val)==s0+2+int(deep)
                counts['S3']+=1
            counts['deeper' if deep else 'ordinary_depth']+=1
        assert higher in (0,r)
        marked.add(s0+int(higher>0))
        counts['models']+=1
    assert marked==set(range(r+1,e+2))
    counts['cutoffs']+=1
if __name__=='__main__':
    counts=Counter()
    if not __debug__:raise ValueError('Run without -O')
    for p,f in [(5,1),(7,1),(11,1),(13,1),(5,2),(7,2),(17,1),(19,1)]:
        before=counts.copy()
        for e in range((p+1)//2,p):
            for H in [2,4]:
                if H==4 and f==1 and p%4==1:continue
                if H==2 and f==2 and p%4==1:continue
                test(p,f,e,H,counts)
        print('p',p,'f',f,dict(counts-before),flush=True)
    print('All checks passed',dict(counts))
