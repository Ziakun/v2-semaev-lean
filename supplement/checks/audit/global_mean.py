"""Test the unconditional moment identity, direct ternary counts and group convolutions."""
import csv,sys
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product,combinations_with_replacement
from math import comb
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'finite'))
from small import table,smooth
from mean import spectrum,mean

@lru_cache(None)
def depth(q,l,a):
    return mean(spectrum(q,l,a),q)

def D(m,u,r):
    assert r and m%u==0
    c=(m-u)**r+(m//u-1)*(-u)**r
    assert c%m==0
    return c//m

def C(m,n,u,a,b,l):
    if a*b:return u*D(m,u,a)*D(n,u,b)*(u-1)**l
    if a+b:return D(m if a else n,u,a+b)*(u-1)**l
    return ((u-1)**l+(u-1)*(-1)**l)//u

def allmeans(q,m,n,u,r):
    result=0
    for a in range(r+1):
        for b in range(r-a+1):
            l=r-a-b
            count=C(m,n,u,a,b,l)
            if count:
                result+=comb(r,a)*comb(r-a,b)*2**l*count*depth(q,l,int(a>0)+int(b>0))
    return result/(2*q**r)

def group(m,d,r):
    # m order, d smaller divisor. Independent convolutions in the actual group.
    e=m//d
    g=list(product(range(d),range(e)))
    H={x for x in g if (2*x[0])%d==0 and (2*x[1])%e==0}
    u=len(H)
    sheets=[]
    for X in [set(g)-H,H-{(0,0)}]:
        cur=Counter({(0,0):1});out=[]
        for a in range(1,r+1):
            nxt=Counter()
            for (x,y),w in cur.items():
                for j,k in X:nxt[(x+j)%d,(y+k)%e]+=w
            cur=nxt;out.append(cur[0,0])
            if not sheets:assert all(cur[h]==D(m,u,a) for h in H)
            else:assert cur[0,0]==C(m,m,u,0,0,a)
        sheets.append(out)
    return u

def run():
    groupcases=set(); keys=Counter();nrep=0;triples=0
    for row in csv.DictReader(open('finite/permutations.csv')):
        q,a,b,c,m,d,n,v=[int(row[x]) for x in 'p a b c m u n v'.split()]
        if q>43:continue
        groupcases.add((m,d));groupcases.add((n,v))
        u=1 if m%2 else 4 if d%2==0 else 2
        s=(u-1)*(u-2);L=q*(q-1)+(q+1-m)**2
        assert sum(len(f) for x in table((a,b,c),q) for f in x)==L
        M=allmeans(q,m,n,u,3)
        assert q*q*(q-1)*M==L+Q(s*q*q,q*q+q+1)
        nrep+=1;triples+=q**3
        keys[q,abs(q+1-m),u,m,n]+=1
    count9=0
    for a,b,c in product(range(9),repeat=3):
        if not smooth(a,b,c,3):continue
        roots=[(x**3+a*x*x+b*x+c)%3 for x in range(3)]
        t=roots.count(2)-roots.count(1);s=6 if roots.count(0)==3 else 0
        assert sum(len(f) for x in table((a,b,c),9) for f in x)==27*s+9*(6+t*t-s)
        count9+=1
    assert count9==486
    print('S3 reps',nrep,'triples',triples,'mod 9 models',count9)

    for m,d in groupcases:group(m,d,8)
    print('abstract group types',len(groupcases),'power sums through 8')
    obs={}
    with open('global_mean.csv','w',newline='') as f:
        w=csv.writer(f);w.writerow(['q','abs_trace','H','representatives']+['mean_'+str(i) for i in range(3,9)])
        for q,t,u,m,n in sorted(keys):
            z=[allmeans(q,m,n,u,r) for r in range(3,9)]
            assert obs.setdefault((q,z[0]),(t,u,z))==(t,u,z)
            w.writerow([q,t,u,keys[q,t,u,m,n]]+z)
    print('number of different (q,mean_3):',len(obs))
    print('OK')
if __name__=='__main__':run()
