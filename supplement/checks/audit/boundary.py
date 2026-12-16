"""Exact local division polynomials for K=Q_p(pi), pi^(p-1)=sign*p.
All lifts of one coefficient through p+1 digits for p=3,5. No dependencies."""
import csv,itertools
from functools import lru_cache
from collections import Counter

def ring(p,sign):
    e=p-1
    base=sign*p
    mod=p**((3*p+e-1)//e)
    class R(tuple):
        def __new__(cls,a):
            if isinstance(a,cls):return a
            if isinstance(a,int):a=(a,)+(0,)*(e-1)
            return tuple.__new__(cls,(x%mod for x in a))
        def __add__(s,t):return R(a+b for a,b in zip(s,R(t)))
        __radd__=__add__
        def __neg__(s):return R(-a for a in s)
        def __sub__(s,t):return s+(-t)
        def __rsub__(s,t):return t+(-s)
        def __mul__(s,t):
            if isinstance(t,int):return R(x*t for x in s)
            z=[0]*e
            for i,x in enumerate(s):
                for j,y in enumerate(t):
                    if i+j>=e:z[i+j-e]+=x*y*base
                    else:z[i+j]+=x*y
            return R(z)
        __rmul__=__mul__
        def __pow__(s,n):
            k=R(1)
            while n:
                if n%2:k=k*s
                s=s*s;n//=2
            return k
        def v(s):
            z=3*p
            for i,x in enumerate(s):
                if x:
                    j=i
                    while x%p==0:x//=p;j+=e
                    z=min(z,j)
            return z
    return R,R([0,1]+[0]*(e-2)),pow(2,-1,mod)

def values(p,A,B,R,half):
    # y^2=x^3+A*x^2+B*x+1, P=(0,1).
    b2=4*A;b4=2*B;b6=4;b8=4*A-B*B
    @lru_cache(None)
    def d(k):
        if k==0:return R(0)
        if k==1:return R(1)
        if k==2:return R(2)
        if k==3:return b8
        if k==4:return 2*(b4*b8-b6*b6)
        m=k//2
        if k%2:return d(m+2)*d(m)**3-d(m-1)*d(m+1)**3
        return half*d(m)*(d(m+2)*d(m-1)**2-d(m-2)*d(m+1)**2)
    for n in (p,p*p):
        assert d(n-1).v()==d(n+1).v()==0
    return d(p).v(),d(p*p).v()

def selection(p):
    R,t,half=ring(p,-1)
    for a,b in itertools.product(range(p),repeat=2):
        if not (a*a*b*b-4*b**3-4*a**3-27+18*a*b)%p:continue
        try:
            if values(p,R(a),R(b),R,half)[0]==0:continue
            if values(p,R(a)+t,R(b),R,half)[0]!=1:continue
        except AssertionError:continue
        return a,b
    raise AssertionError('No model')
def test(p,sign):
    a,b=selection(p)
    R,t,half=ring(p,sign)
    e=p-1
    assert t**e==R(p*sign)
    cases=[]
    for z in itertools.product(range(p),repeat=p):
        u=R(0)
        for i in reversed(z):u=t*(u+i)
        x,y=values(p,R(a)+u,R(b),R,half)
        assert x>=1
        if x>1 or sign>0:assert min(2*p,y)==min(2*p,x+e)
        if x==1 and sign<0:assert y>=p+1
        cases.append((''.join(map(str,z)),x,y))
    m=2*p
    def key(x,y,h):
        if sign>0:return min(h,p,x),0
        return min(h,p+1,x),min(h,2*p,y)
    hist=[len({key(x,y,h) for _,x,y in cases}) for h in range(1,m+1)]
    predicted=[min(p,h) if sign>0 else h for h in range(1,m+1)]
    assert hist==predicted,(hist,predicted)
    bykey=Counter(key(x,y,m) for _,x,y in cases)
    cnt=p+1 if sign<0 else p
    assert len(bykey)==(2*p if sign<0 else p)
    seen={};example=None
    for digits,x,y in cases:
        prefix=digits[:cnt-2]
        res=key(x,y,m)
        if prefix in seen and seen[prefix][1]!=res:
            example=(seen[prefix],(digits,res));break
        seen[prefix]=(digits,res)
    assert example
    print('p, sign, A, B, rows',p,sign,a,b,len(cases))
    print('capped mark counts by h:',hist)
    print('coefficient sharpness:',example)
    print('orbits and weights:',sorted(bykey.items()))
    return [(p,sign,a,b,d,x,y,*key(x,y,m)) for d,x,y in cases]
if __name__=='__main__':
    with open('boundary.csv','w',newline='') as f:
        w=csv.writer(f);w.writerow(('p','pi_power_sign','A','B','digits_from_pi','delta_p_cap3p','delta_pp_cap3p','key1','key2'))
        for p in (3,5):
            for sign in (-1,1):w.writerows(test(p,sign))
