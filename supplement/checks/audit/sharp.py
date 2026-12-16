"""Integer Sylvester determinants at nominal degree."""
from math import factorial
from itertools import product
from sympy import Matrix
import csv
def s3(x,y,A,B):
    return [(x-y)**2,-2*((x+y)*(x*y+A)+2*B),(x*y-A)**2-4*B*(x+y)]
def interpolate(ys):
    out=[0]*len(ys);v=[1]
    for i in range(len(ys)):
        m=factorial(i)
        assert ys[0]%m==0
        for j,a in enumerate(v):out[j]+=a*(ys[0]//m)
        v=[b-i*a for a,b in zip(v+[0],[0]+v)]
        ys=[y-x for x,y in zip(ys,ys[1:])]
    return out[::-1]
def sn(xs,A,B):
    a=s3(*xs[:2],A,B)
    for x in xs[2:-1]:
        d=len(a)-1
        def f(z):
            b=s3(x,z,A,B)
            rows=[a+[0],[0]+a]+[[0]*j+b+[0]*(d-1-j) for j in range(d)]
            return int(Matrix(rows).det(method='domain-ge'))
        a=interpolate([f(z) for z in range(2*d+1)])
    v=0
    for c in a:v=v*xs[-1]+c
    return v
def add(P,Q,A,p):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u and (y+v)%p==0:return None
    t=(3*x*x+A)*pow(2*y,-1,p)%p if x==u else (y-v)*pow(x-u,-1,p)%p
    xx=(t*t-x-u)%p
    return xx,(t*(x-xx)-y)%p
def test(p,A,B,xs,l,s=1):
    fibers=[[(x%p,y) for y in range(p) if (x**3+A*x+B-y*y)%p==0] for x in xs]
    assert sum(len(f)==1 for f in fibers)==l
    R=0
    for ps in product(*fibers):
        tot=None
        for P in ps:tot=add(tot,P,A,p)
        R+=tot is None
    N=sn(xs,A,B)
    assert R and N
    t=N;v=0
    while t%p==0:v+=1;t//=p
    assert (2**max(1,l))*R*s==4*v
    return (p,A,B,len(xs),l,' '.join(map(str,xs)),N,v,R,s)

rows=[test(7,0,1,[1,2,4],0),test(19,-1,1,[1,2,3,4],0)]
assert [r[6] for r in rows]==[-56,-258096]
P=next((x,y) for x,y in product(range(11),repeat=2) if y and (y*y-x**3+x)%11==0 and add((x,y),(x,y),-1,11)==(x,-y%11))
T=(0,0)
for n in range(3,8):
    for j in [1,2,3]:rows.append(test(7,0,1,[7**j]+[0]*(n-1),0,j))
    for l in [*range(1,n-1),n]:
        m=n-l
        if m==0: xs=[0]*l if l%2==0 else [0,1,-1]+[0]*(l-3)
        else: xs=[0]*l+[P[0]]*(m-1)+[add(P,T,-1,11)[0] if l%2 else P[0]]
        xs[0]+=11
        rows.append(test(11,-1,0,xs,l))
with open('sharp.csv','w',newline='') as f:
    w=csv.writer(f);w.writerow('p A B n branches inputs S_n valuation R ratio'.split());w.writerows(rows)
print("Validated",len(rows),"cases. Equalities",sum(r[-1]==1 for r in rows),"Strict",sum(r[-1]>1 for r in rows))
print("T4:",rows[:2])
print("n=7:",rows[-1])
