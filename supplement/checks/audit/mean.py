"""Exact expected valuation per active sign orbit: power sums and independent shell convolution."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from math import comb
import csv

def compositions(k):
    for a in range(k+1):
        for b in range(k-a+1):
            for c in range(k-a-b+1):
                yield (a,b,c,k-a-b-c)

def spectrum(q,k,anchor):
    # P(t) = sum_j c_j q^(-j n) for t=2n+1 or 2n+2
    w=[Q(1,2*q+2)]*2+[Q(q,2*q+2)]*2
    both=[]
    for parity in (0,1):
        out=defaultdict(Q)
        for idx in compositions(k):
            coef=Q(1);m=k;factors=[]
            for i,d in enumerate(idx):
                coef*=comb(m,d)*w[i]**d;m-=d
                b=int(i>=2)*parity
                if i<anchor:factors.append([(1,Q(1))])
                elif d==0:factors.append([(0,Q(1))])
                else:
                    z=Q(1,q**(2*d-1))
                    u=(-1)**d*(q-1)*q**(d-1)*z/(1-z)
                    factors.append([(1,(1+u)/q**b),(2*d,-u/q**(2*d*b))])
            for term in product(*factors):
                val=coef; j=0
                for deg,c in term:val*=c;j+=deg
                out[j]+=val
        assert not out[0]
        both.append({j:c for j,c in out.items() if c})
    return both

def tail(S,q,t):
    n,b=divmod(t-1,2)
    return sum(c/q**(n*j) for j,c in S[b].items())

def mean(S,q):
    return sum(c/(1-Q(1,q**j)) for part in S for j,c in part.items())/2

def direct(q,t,anchor,carry):
    # Two different finite filtered group laws, direct convolution on a product.
    lens=[(t-1)//2]*2+[t//2]*2
    mods=[q**n for n in lens]
    def add(x,y,i):
        if carry:return (x+y)%mods[i]
        z=0
        for j in range(lens[i]):
            a=q**j
            z+=((x//a+y//a)%q)*a
        return z
    zero=(0,)*4
    D={ (x,0,0,0):Q(1,mods[0]) for x in range(mods[0])} if anchor else {zero:Q(1)}
    steps=[]
    for i,n in enumerate(lens):
        for j in range(n):
            s=[x for x in range(1,mods[i]) if not x%q**j and x%q**(j+1)]
            m=2*j+(2 if i<2 else 1)
            for x in s: steps.append((i,x,Q(q-1,2*q**m*len(s))))
    stay=1-sum(w for i,x,w in steps)
    assert stay==Q(1,q**(t-1))
    yield D.get(zero,0)
    for _ in range(6):
        E=defaultdict(Q)
        for v,w in D.items():
            E[v]+=stay*w
            for i,x,u in steps:
                a=v[:i]+(add(v[i],x,i),)+v[i+1:]
                E[a]+=w*u
        D=E
        assert sum(D.values())==1
        yield D.get(zero,0)

if __name__=='__main__':
    checks=0;table=[]
    for q,limit in [(3,5),(5,3),(7,3),(9,3),(25,2)]:
        for anchor in (0,1):
            specs={k:spectrum(q,k,anchor) for k in range(1-anchor,7)}
            for k,S in specs.items():
                mu=mean(S,q)
                if k==0:assert mu==Q(q,q-1)
                if k==1 and anchor:assert mu==Q(q,2*(q-1))
                if k:assert tail(S,q,2)==Q(2,2**k*q)+Q(2**k-2,2**k*q*q)
                assert tail(S,q,1)==1
                for N in (1,2,3,5):
                    lower=sum(tail(S,q,t) for t in range(1,2*N+1))/2
                    assert 0<=mu-lower<=Q(q,q**N*(q-1))
                table.append((q,anchor,k,str(mu),float(mu)))
            for t in range(1,limit+1):
                for carry in (0,1):
                    for k,b in enumerate(direct(q,t,anchor,carry)):
                        if k in specs:
                            assert b==tail(specs[k],q,t),(q,t,anchor,carry,k,b)
                            checks+=1
            print(q,anchor,limit,'OK',flush=True)
    with open('mean.csv','w',newline='') as f:
        w=csv.writer(f);w.writerow('q unramified_input branches exact_mean_per_active_label decimal'.split());w.writerows(table)
    print('OK',checks,'direct tails,',len(table),'rational means')
