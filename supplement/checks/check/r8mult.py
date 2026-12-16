"""Independent univariate multiplicity check, characteristic 3 included.
Uses the nominal-degree quadratic resultant via power sums.
Counts signed points in E(F_{p^2}) by actual group addition.
"""
from itertools import product,combinations_with_replacement
from collections import Counter
from math import comb

def run(p,m):
    eta=next(i for i in range(1,p) if pow(i,(p-1)//2,p)==p-1)
    # F_p[sqrt(eta)] as coefficient pairs
    def sub(x,y):return ((x[0]-y[0])%p,(x[1]-y[1])%p)
    def mul(x,y):return ((x[0]*y[0]+eta*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
    def inv(x):
        z=pow(x[0]*x[0]-eta*x[1]*x[1],-1,p)
        return (x[0]*z%p,-x[1]*z%p)
    zero=(0,0)
    def square(x):return mul(x,x)
    def vprod(x,y):
        z=[0]*(len(x)+len(y)-1)
        for i,a in enumerate(x):
            if a:
                for j,b in enumerate(y):z[i+j]+=a*b
        return [j%p for j in z]
    def result(F,x):
        # F in Y of nominal degree D. Second factor S3(Y,x,X).
        a=[x*x%p,-2*x%p,1]
        nb=[(2*x*B+4*C)%p,(2*x*x+4*A*x+2*B)%p,2*x%p]
        c=[(B*B-4*C*(x+A))%p,(-2*B*x-4*C)%p,x*x%p]
        D=len(F)-1
        ap=[[1]];cp=[[1]];P=[[2],nb]
        ac=vprod(a,c)
        for j in range(1,D+1):
            ap.append(vprod(ap[-1],a));cp.append(vprod(cp[-1],c))
            if j>=2:P.append([(r-t)%p for r,t in zip(vprod(nb,P[-1]),vprod(ac,P[-2]))])
        g=[0]*(2*D+1)
        for i in range(D+1):
            if not F[i]:continue
            for j in range(i+1):
                if not F[j]:continue
                v=vprod(ap[D-i],cp[j])
                if i!=j:v=vprod(v,P[i-j])
                for k,r in enumerate(v):g[k]+=F[i]*F[j]*r
        return [z%p for z in g]
    def mult(f,x):
        # Hasse derivatives, or Taylor coefficients in the local coordinate.
        for k in range(len(f)):
            if sum(f[i]*comb(i,k)*pow(x,i-k,p) for i in range(k,len(f)))%p:return k
        raise AssertionError('identically zero slice')
    totals=Counter()
    for A,B,C in product(range(p) if p==3 else [0],range(p),range(p)):
        if not (A*A*B*B-4*B**3-4*A**3*C-27*C*C+18*A*B*C)%p:continue
        def rhs(x):return (x**3+A*x*x+B*x+C)%p
        def add(P,Q):
            if P is None:return Q
            if Q is None:return P
            x,y=P;z,t=Q
            if x!=z:s=mul(sub(y,t),inv(sub(x,z)))
            elif y==zero or y!=t:return None
            else:
                k=mul((3,0),square(x))
                k=sub(k,sub(mul((-2*A,0),x),(B,0)))
                s=mul(k,inv(mul((2,0),y)))
            X=sub(sub(sub(square(s),(A,0)),x),z)
            return X,sub(mul(s,sub(x,X)),y)
        Y={x:next(y for y in product(range(p),repeat=2) if square(y)==(rhs(x),0)) for x in range(p)}
        roots={x:[((x,0),Y[x])]+([((x,0),sub(zero,Y[x]))] if rhs(x) else []) for x in range(p)}
        totals['models']+=1
        def walk(prefix,f,sums,L):
            if len(prefix)>=2:
                totals['polynomials']+=1
                assert len(f)==1+2**(len(prefix)-1)
                for t in range(p):
                    branched=int(rhs(t)==0)
                    actual=sum(sums.get(v,0) for v in roots[t])
                    l=L+branched
                    M=mult(f,t)
                    assert 2*(1+branched)*M==actual*2**l,(p,A,B,C,prefix,t,actual,M,l)
                    totals['slices']+=1
                    if actual:
                        totals['roots']+=1
                        if branched:totals['branch_roots']+=1
                        if any(Y[w][1] for w in prefix+(t,)):totals['nonrational_roots']+=1
            if len(prefix)==m-1:return
            for z in range(prefix[-1],p):
                new=Counter()
                for P,times in sums.items():
                    for Q in roots[z]:new[add(P,Q)]+=times
                walk(prefix+(z,),result(f,z),new,L+int(rhs(z)==0))
        for x in range(p):walk((x,),[-x,1],Counter(roots[x]),int(rhs(x)==0))
    print('p',p,'through n',m,dict(totals),flush=True)
    return totals
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    totals=Counter()
    for p,m in [(3,7),(5,6),(7,6)]:totals.update(run(p,m))
    print('PASS',dict(totals))
