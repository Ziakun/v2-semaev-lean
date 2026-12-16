"""Independent polynomial test of the C++ certificates, including Z/9Z."""
import csv
from collections import Counter
from itertools import permutations, product, combinations_with_replacement
from math import lcm

def smooth(a,b,c,p):
    return (a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c)%p!=0

def table(E,p):
    a,b,c=E
    # Full ordered triple scan. This uses a permutation-symmetric formula
    # instead of the quadratic coefficient form and square roots in finite.cpp.
    return [[tuple(z for z in range(p) if
        ((x*y+(x+y)*z-b)**2-4*(x+y+z+a)*(x*y*z+c))%p==0)
        for y in range(p)] for x in range(p)]

def decode(F):
    p=len(F)
    branch={i for i in range(p) if not F[i][i]}
    h=len(branch)+1
    assert h in (1,2,4)
    free=set(range(p))-branch
    sides=[]
    while free:
        x=min(free)
        cl={y for y in free if F[x][y]}
        assert x in cl
        free-=cl
        assert all(bool(F[i][j])==(j in cl) for i in cl for j in cl|free)
        sides.append(cl)
    assert len(sides)<=2
    while len(sides)<2:sides.append(set())
    def order(x):
        old=None
        pos=x
        for k in range(2,2*p+3):
            out=list(F[x][pos])
            if x==pos:out.append(None)
            assert 1<=len(out)<=2
            if len(out)==1:out*=2
            out.remove(old)
            old,pos=pos,out[0]
            if pos is None:return k
        raise ValueError('no return to the origin')
    key=[]
    for side in sides:
        m=2*len(side)+h
        exponent=lcm(*(order(x) for x in branch|side))
        assert m%exponent==0
        key.append((m,m//exponent))
    return tuple(v for pair in sorted(key) for v in pair)

def first_levels():
    data={}
    certs=wt=triples=0
    base={}
    with open('permutations.csv',newline='') as src:
        for r in csv.DictReader(src):
            p=int(r['p'])
            if p>43:break
            n=int(r['model'])
            E=tuple(int(r[s]) for s in ('a','b','c'))
            assert smooth(*E,p)
            F=table(E,p)
            coeff=tuple(int(r[s]) for s in ('m','u','n','v'))
            assert decode(F)==coeff
            anchor=int(r['anchor'])
            if anchor==n:data[p,n]=F
            T=data[p,anchor]
            pi=tuple(map(int,r['permutation'].split()))
            assert sorted(pi)==list(range(p))
            for i in range(p):
                for j in range(p):
                    assert tuple(sorted(pi[t] for t in F[i][j]))==T[pi[i]][pi[j]]
            certs+=1;wt+=int(r['weight']);triples+=p**3
            if p==3:base[E]=coeff
    print('Independent S3 scans through p=43:',certs,'representatives,',wt,'equations,',triples,'triples')
    assert len(base)==18 and (certs,wt,triples)==(318,7986,10909818)
    return base

def metric_group():
    P=list(permutations(range(3)))
    out=set()
    for a,t0,t1,t2 in product(P,repeat=4):
        b=t0,t1,t2
        f=tuple(a[i%3]+3*b[i%3][i//3] for i in range(9))
        assert sorted(f)==list(range(9))
        assert all(((i-j)%3==0)==((f[i]-f[j])%3==0) for i,j in product(range(9),repeat=2))
        out.add(f)
    assert len(out)==1296
    return sorted(out)

def level9(bases):
    triples=list(combinations_with_replacement(range(9),3))
    assert len(triples)==165
    positions={t:i for i,t in enumerate(triples)}
    perms=metric_group()
    masks=[[1<<positions[tuple(sorted((f[x],f[y],f[z])))] for x,y,z in triples] for f in perms]
    bins=Counter()
    total=0
    for E in product(range(9),repeat=3):
        if not smooth(*E,3):continue
        total+=1
        key=bases[tuple(a%3 for a in E)]
        F=table(E,9)
        valid=[i for i,(x,y,z) in enumerate(triples) if z in F[x][y]]
        best=min(sum(mask[i] for i in valid) for mask in masks)
        diagonal=int(any(i in F[i][i] for i in range(9)))
        bins[key,diagonal,best]+=1
    assert total==486 and len(bins)==7
    assert len({t for _,_,t in bins})==7
    assert len({(k,d) for k,d,_ in bins})==7
    assert len({k for k,d,_ in bins})==5
    print('Z/9Z:',total,'smooth equations,',len(perms),'isometries,',len(bins),'types')
    with open('nine.csv','w',newline='') as dest:
        out=csv.writer(dest)
        out.writerow(['m','u','n','v','diagonal9','models9','canonical_mask_hex'])
        for (key,b,t),cnt in sorted(bins.items()):
            print(key,b,cnt,hex(t));out.writerow([*key,b,cnt,hex(t)])

if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    level9(first_levels())

