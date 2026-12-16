"""Residual and unramified counts by two methods. Standard library only."""
from csv import DictReader,writer
from math import isqrt,gcd,lcm
from fractions import Fraction

def factor(n):
    F=[]
    d=2
    while d*d<=n:
        if n%d==0:
            a=0
            while n%d==0:n//=d;a+=1
            F.append((d,a))
        d+=1
    if n>1:F.append((n,1))
    return F

def divisors(F):
    D=[1]
    for d,k in F:D=[x*d**i for i in range(k+1) for x in D]
    return D

def val(n,l):
    assert n>0
    j=0
    while n%l==0:j+=1;n//=l
    return j

def admissible(p,f,t):
    q=p**f
    return (t*t==4*q or t%p!=0 or t==0 and (f%2 or p%4!=1)
            or f%2==0 and t*t==q and p%3!=1
            or f%2 and p==3 and t*t==3*q)

def labels(p,f):
    q=p**f
    D=divisors(factor(q-1))
    keys=set()
    for t in range(isqrt(4*q)+1):
        if not admissible(p,f,t):continue
        m,n=q+1-t,q+1+t
        if t*t==4*q:keys.add((m,isqrt(m),n,isqrt(n)));continue
        for u in D:
            if m%(u*u):continue
            for v in D:
                if n%(v*v)==0 and (u-v)%2==0:keys.add((m,u,n,v))
    return keys

def trace_count(p,f):
    q=p**f;H=isqrt(4*q)
    F=factor(q-1)
    ordinary=supersingular=lifts=0
    for t in range(H+1):
        if not admissible(p,f,t):continue
        m,n=q+1-t,q+1+t
        c=1
        if t*t!=4*q:
            for l,b in F:
                c*=1+min(b,max(val(m,l),val(n,l))//2)
        if t%p:
            a=val(m*n,p)
            assert a<=f
            ordinary+=c
            lifts+=a*c
        else:supersingular+=c
    return ordinary,supersingular,lifts

def crt(p,f):
    q=p**f;H=isqrt(4*q)
    F=factor(q-1);D=divisors(F)
    terms=ordinary=lifts=0
    density=Fraction(0)
    def count(z,m):
        return H//m if z==0 else (H-z)//m+1
    for u in D:
        for v in D:
            if gcd(u,v)>2 or (u-v)%2:continue
            # Solve t=q+1 mod u², t=-(q+1) mod v².
            a,b=u*u,v*v
            g=gcd(a,b)
            assert 2*(q+1)%g==0
            mod=lcm(a,b)
            x=(q+1+a*((-2*(q+1)//g)*pow(a//g,-1,b//g)))%mod
            assert (q+1-x)%a==0 and (q+1+x)%b==0
            def lifted(y,m):
                t=x+mod*((y-x)*pow(mod,-1,m)%m)
                assert 0<=t<mod*m and (t-y)%m==0
                return count(t,mod*m)
            ordinary+=count(x,mod)-lifted(0,p)
            for i in range(1,f+1):
                lifts+=lifted(1,p**i)+lifted(-1,p**i)
            terms+=1;density+=Fraction(1,mod)
    check=Fraction(1)
    for l,b in F:
        check*=1+sum(Fraction(1 if l==2 and i==1 else 2,l**(2*i)) for i in range(1,b+1))
    assert check==density and Fraction(5,4)<=density<Fraction(17,8)
    assert abs(ordinary-H*density*Fraction(p-1,p))<=2*terms
    assert abs(lifts-H*density*sum(Fraction(2,p**i) for i in range(1,f+1)))<=2*f*terms
    return ordinary,lifts,density,terms

def run():
    known={}
    with open('counts.csv',newline='') as src:
        for row in DictReader(src):
            known[int(row['p'])]=(int(row['types_mod_p']),int(row['types_Qp_predicted']))
    fields=[]
    for p in range(3,10008,2):
        if any(p%d==0 for d in range(3,isqrt(p)+1,2)):continue
        f=1
        while p**f<=10007 or (p==3 and f<=18):
            fields.append((p**f,p,f));f+=1
    counter=0
    with open('formula.csv','w',newline='') as all_out,open('threes.csv','w',newline='') as three_out:
        out=writer(all_out)
        th=writer(three_out)
        out.writerow(('q','p','f','ordinary_pairs','supersingular_pairs','extra_unramified','residual_pairs','unramified_total','density','crt_progressions'))
        th.writerow(('f','3^f','residual','unramified_3adic'))
        for q,p,f in sorted(fields):
            a,b,c=trace_count(p,f)
            d,e,W,T=crt(p,f)
            assert a==d and c==e
            if q<=10007:out.writerow((q,p,f,a,b,c,a+b,a+b+c,W,T))
            if q in known:
                assert (a+b,a+b+c)==known[q];counter+=1
            if p==3:
                assert b==3
                print(p,f,q,a+b,a+b+c)
                th.writerow((f,q,a+b,a+b+c))
    print('Prime fields <=10007:',sum(f==1 for q,p,f in fields if q<=10007))
    print('Higher odd prime powers <=10007:',sum(f>1 for q,p,f in fields if q<=10007))
    print('Checks against direct prime-field data:',counter)
    print('Ordinary trace counts and local weights agree with CRT. Density and error checks OK.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    run()

