"""Compare actual quartic tails to two-sided constraints from the predicted signed-depth spectrum."""
from itertools import product
from fractions import Fraction as Q
from math import factorial,prod
from collections import Counter,defaultdict
from functools import lru_cache
from mean import mean,tail,spectrum
from global_mean import allmeans
import csv
@lru_cache(None)
def S(p,l,a):return spectrum(p,l,a)
def trunc(p,l,a,D):
    u=S(p,l,a)
    h=int(2*D)
    return sum((tail(u,p,t) for t in range(1,h+1)),Q(0))/2+(D-Q(h,2))*tail(u,p,h+1)

def probe(p,A,B,C,xs):
    eta=2 # nonsquare for both 3 and 5
    def add(P,Q0,mu):
        if P is None:return Q0
        if Q0 is None:return P
        x,y=P;z,w=Q0
        if x==z and (y+w)%p==0:return None
        if x==z:k=(3*x*x+2*A*x+B)*pow(2*mu*y,-1,p)%p
        else:k=(w-y)*pow(z-x,-1,p)%p
        u=(mu*k*k-A-x-z)%p
        return u,(k*(x-u)-y)%p
    def ords(x):
        c=(x**3+A*x*x+B*x+C)%p
        if not c:return (1,0)
        return next((mu,y) for mu in (1,eta) for y in range(p) if mu*y*y%p==c)
    v=[ords(x) for x in xs]
    non={mu for mu,y in v if y}
    l=sum(y==0 for mu,y in v)
    M=0
    for signs in product((1,-1),repeat=3):
        totals={1:None,eta:None}
        for x,(mu,y),d in zip(xs,v,(1,)+signs):
            totals[mu]=add(totals[mu],(x,(y*d)%p),mu)
        r=totals[1]
        if r==totals[eta] and (r is None or not r[1]):M+=1
    return M,l,len(non)

rows=defaultdict(lambda:[0,0,0,0,0])
tested=0;active=0;exact=0
for line in open("quartic_means.dat"):
    p,h,A,B,C,*rest=map(int,line.split())
    xs=rest[:4];counts=rest[4:]
    W=sum(counts)
    assert W==24//prod(factorial(a) for a in Counter(xs).values())*p**(4*(h-1))
    M,l,a=probe(p,A,B,C,xs);tested+=1
    if M:assert counts[0]==0
    else:assert counts[0]==W
    for j in range(1,h+1):
        real=Q(sum(min(j,i)*b for i,b in enumerate(counts)),W)
        if M:
            active+=1
            d=Q(1,2) if l else Q(1)
            truth=M*mean(S(p,l,a),p)
            low=M*trunc(p,l,a,Q(j,M))
            high=Q(j) if j<=M*d else min(j,M*trunc(p,l,a,j-(M-1)*d))
            assert low<=real<=high and real<=truth,(p,j,xs,M,l,a,low,real,high,truth)
            if low==high:exact+=1
        else:low=high=truth=0
        Z=rows[p,A,B,C,j]
        for idx,vv in enumerate([1,low,real,high,truth]):Z[idx]+=W*vv

with open("quartic_means.csv","w",newline='') as f:
    w=csv.writer(f);w.writerow("p A2 A4 A6 cap t u ordered_weight lower actual upper uncapped_predicted".split())
    for (p,A,B,C,j),(den,lo,v,hi,full) in sorted(rows.items()):
        y=[(x**3+A*x*x+B*x+C)%p for x in range(p)]
        m=1+sum(k*k%p==c for c in y for k in range(p))
        n=2*(p+1)-m
        u=1+y.count(0);t=p+1-m
        assert full/den==allmeans(p,m,n,u,4)
        w.writerow((p,A,B,C,j,t,u,den,lo/den,v/den,Q(hi,den),full/den))
print('Conditional residue multisets:',tested)
print('All multiset-cap comparisons:',sum(4 if int(s.split()[0])==3 else 3 for s in open('quartic_means.dat')))
print('Active multiset-cap comparisons:',active,'with coincident lower/upper:',exact)
print('Mean rows:',len(rows),'ordered tuples at top levels:',18*81**4+6*125**4)
print('Quartic Sylvester valuations match support and all predicted cap bounds. Uncapped values are predictions, also recovered by independent summation over residue patterns.')
