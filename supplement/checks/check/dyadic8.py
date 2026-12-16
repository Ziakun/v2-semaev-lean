"""Exact checks for the dyadic strictness criterion. Run: python3 dyadic8.py

No third-party modules. The main tests use Z and Z[w], w^2+w+1=0.
Reduction at 2 gives F_2 and F_4, with uniformizer 2 in both cases.
A sampled model is *not* required to have a point of order two over the
base field lifting its residual branch. The comparison uses exact integer
Sylvester determinants, even when the leading coefficient specializes to 0.
The separate ramified test uses Z[sqrt(2)] and uniformizer sqrt(2).
The printed weight counts ordered assignments of the first branch digits.
To assign higher digits, sort the first digits stably, apply the given rule,
then undo the same permutation. Symmetry of S_n permits one determinant per
multiset. This does not enumerate all choices of higher digits.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, combinations_with_replacement
from math import factorial, prod
from typing import NamedTuple

# One arithmetic context is used at a time. No result is cached across rings.
RAMIFIED=False

class ZW(NamedTuple):
    a: int
    b: int = 0

    def __add__(x,y):
        if isinstance(y,int): return ZW(x.a+y,x.b)
        return ZW(x.a+y.a,x.b+y.b)

    __radd__=__add__

    def __neg__(x):
        return ZW(-x.a,-x.b)

    def __sub__(x,y):
        return x+(-y)

    def __rsub__(x,y):
        return y+(-x)

    def __mul__(x,y):
        if isinstance(y,int): return ZW(x.a*y,x.b*y)
        if RAMIFIED:
            return ZW(x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a)
        return ZW(x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a-x.b*y.b)

    __rmul__=__mul__

    def exact(x,y):
        if isinstance(y,int): z,d=x,y
        elif RAMIFIED:
            z=x*ZW(y.a,-y.b)
            d=y.a*y.a-2*y.b*y.b
        else:
            z=x*ZW(y.a-y.b,-y.b)
            d=y.a*y.a-y.a*y.b+y.b*y.b
        assert d and not z.a%d and not z.b%d
        return ZW(z.a//d,z.b//d)

    def red(x,m=2):
        if RAMIFIED:
            assert m==2
            return ZW(x.a%2)
        return ZW(x.a%m,x.b%m)

ZERO,ONE,W=ZW(0),ZW(1),ZW(0,1)

def equation(model,x,y):
    a,b,c,d,e=model
    return y*y+(a*x+c)*y-(((x+b)*x+d)*x+e)

def invariants(model):
    a,b,c,d,e=model
    return a*a+4*b,a*c+2*d,c*c+4*e,(a*a+4*b)*e-a*c*d+b*c*c-d*d

def smooth(model):
    b,c,d,e=invariants(model)
    return (-b*b*e-8*c*c*c-27*d*d+9*b*c*d).red()!=ZERO

def add(model,P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    u,v=Q
    a,b,c,d,_=model
    if x==u:
        if (y+v+a*x+c).red()==ZERO: return None
        num,den=3*x*x+2*b*x+d-a*y,2*y+a*x+c
    else:
        num,den=v-y,u-x
    assert den.red()!=ZERO
    slope=(num*den*den).red()  # x^2 is the inverse on F_4^* and F_2^*
    X=(slope*slope+a*slope-b-x-u).red()
    Y=(-y-slope*(X-x)-a*X-c).red()
    assert equation(model,X,Y).red()==ZERO
    return X,Y

def determinant(M):
    """Fraction-free elimination with row pivoting over the integral domain."""
    n=len(M)
    sign,prev=1,ONE
    for j in range(n-1):
        k=next((k for k in range(j,n) if M[k][j]!=ZERO),None)
        if k is None: return ZERO
        if k!=j:
            M[k],M[j]=M[j],M[k]
            sign=-sign
        pivot=M[j][j]
        for r in range(j+1,n):
            for c in range(j+1,n):
                M[r][c]=(pivot*M[r][c]-M[r][j]*M[j][c]).exact(prev)
        prev=pivot
    return sign*M[-1][-1]

def resultant(f,g):
    d,s=len(f)-1,len(g)-1
    rows=[[ZERO]*i+f+[ZERO]*(s-i-1) for i in range(s)]
    rows+=[[ZERO]*i+g+[ZERO]*(d-i-1) for i in range(d)]
    return determinant(rows)

def s3(x,y,b):
    b2,b4,b6,b8=b
    return [(x-y)*(x-y),-(2*x*y+b4)*(x+y)-b6-b2*x*y,
            (x*y-b4)*x*y-b6*(x+y)-b8]

def interpolate(v):
    """Newton interpolation on 0,...,d, retaining all d+1 coefficients."""
    out=[ZERO]*len(v)
    basis=[ONE]
    for j in range(len(v)):
        c=v[0].exact(factorial(j))
        for i,a in enumerate(basis): out[i]+=c*a
        basis=[x-j*y for x,y in zip([ZERO]+basis,basis+[ZERO])]
        v=[y-x for x,y in zip(v,v[1:])]
    return out[::-1]

@lru_cache(maxsize=20000)
def polynomial(xs,b):
    if len(xs)==2: return s3(*xs,b)
    f=polynomial(xs[:-1],b)
    d=2*(len(f)-1)
    return interpolate([resultant(f,s3(xs[-1],ZW(j),b)) for j in range(d+1)])

def evaluation(xs,b):
    if len(xs)==3:
        a,c,d=s3(xs[0],xs[1],b)
        return (a*xs[2]+c)*xs[2]+d
    return resultant(polynomial(xs[:-2],b),s3(xs[-2],xs[-1],b))

def order(value):
    if value==ZERO:return None
    n=0
    while value.red()==ZERO:
        value=value.exact(W if RAMIFIED else 2)
        n+=1
    return n

def multiplicity(row):
    return factorial(len(row))//prod(factorial(c) for c in Counter(row).values())

def patterns(field,model):
    fibres={x:[(x,y) for y in field if equation(model,x,y).red()==ZERO] for x in field}
    branch=[p[0] for p in fibres.values() if len(p)==1]
    if not branch:return
    assert len(branch)==1
    T=branch[0]
    assert add(model,T,T) is None
    ordinary=[x for x in field if len(fibres[x])==2]
    # Dynamic convolution on actual finite-field point tuples.
    for n in range(3,8):
        for k in range(1,n+1):
            if n>=6 and k<4:continue
            for row in combinations_with_replacement(ordinary,n-k):
                counts=Counter({None:1})
                for x in row+(T[0],)*k:
                    new=Counter()
                    for P in fibres[x]:
                        for Q,m in counts.items():new[add(model,P,Q)]+=m
                    counts=new
                if counts[None]:yield (n,k,counts[None]),(model,T,row)

def model_selection(field):
    """One witness per attainable (n,k,R) and a second with shifted branch centre."""
    bykey=defaultdict(dict)
    total=0
    for model in product(field,repeat=5):
        if not smooth(model):continue
        total+=1
        for key,item in patterns(field,model):
            _,(x,y),row=item
            # Hensel lift: fix y, solve for x. The projection is ramified at T.
            ds=[u for u in field if equation(model,x+2*u,y).red(4)==ZERO]
            assert len(ds)==1
            shift=ds[0]
            # Prefer low-complexity coefficients and repeating abscissas.
            score=(len(set(row)),sum(a!=ZERO for a in model),model,row)
            bucket=bykey[key]
            shifted=int(shift!=ZERO)
            if shifted not in bucket or score<bucket[shifted][0]:
                bucket[shifted]=(score,item,shift)
    return total,bykey

def perform(q,field,key,item,shift,round_id):
    model,(x,y),row=item
    n,k,R=key
    b=invariants(model)
    pi=W if RAMIFIED else ZW(2)
    bound=2**k*R
    assert bound%4==0
    strict=zero=weight=wrong_centre=computations=0
    base=tuple(v+pi*field[(j+round_id)%q]+pi*pi*(j+1) for j,v in enumerate(row))
    for digits in combinations_with_replacement(field,k):
        mult=multiplicity(digits)
        # The first family uses fixed representatives modulo pi squared.
        # In the second family each branch digit acquires a different high part.
        extra=ZERO if round_id==0 else pi*pi
        lifts=base+tuple(x+pi*u+extra*(j+1) for j,u in enumerate(digits))
        expected=(sum(digits,ZERO)-k*shift).red()==ZERO
        if expected!=(sum(digits,ZERO).red()==ZERO):wrong_centre+=mult
        value=evaluation(lifts,b)
        v=order(value)
        observed=v is None or 4*v>bound
        assert (v is None or 4*v>=bound) and expected==observed,(
            q,key,model,lifts,shift,expected,value,v)
        strict+=mult*observed
        zero+=mult*(v is None)
        weight+=mult
        computations+=1
    assert weight==q**k and q*strict==weight
    return [computations,weight,strict,zero,wrong_centre]

def ramified():
    """Check e=2 over Q_2(sqrt(2)) with two coefficient lifts."""
    global RAMIFIED
    polynomial.cache_clear()
    RAMIFIED=True
    assert W*W==ZW(2) and order(W)==1 and order(ZW(2))==2
    field=(ZERO,ONE)
    stats=[0]*6
    for delta in field:
        # y^2 + x*y = x^3 + 1 + pi*delta. Branch T=(0,1).
        model=(ONE,ZERO,ZERO,ZERO,ONE+W*delta)
        assert smooth(model)
        # At y=1 the x derivative is 1 modulo pi, centre x=pi*delta mod pi^2.
        assert equation(model,W*delta,ONE).red(2)==ZERO
        assert equation(model,W*delta,ONE).b%2==0
        for key,item in patterns(field,model):
            assert item[1]==(ZERO,ONE)
            for rnd in (0,1):
                vals=[1]+perform(2,field,key,item,delta,rnd)
                for i,x in enumerate(vals): stats[i]+=x
    print("additional ramified q=2 e=2 :",*stats)
    assert stats[2]==2*stats[3] and stats[-1]>0
    polynomial.cache_clear()
    RAMIFIED=False

def main():
    assert __debug__
    print("Prediction: strict iff the sum of centred first digits vanishes.")
    print("Exact zero evaluations are counted as strict and listed separately.")
    print("q n k distinct_R cases direct_evaluations weight strict exactZeros uncentredErrors")
    for field in [(ZERO,ONE),(ZERO,ONE,W,W+ONE)]:
        q=len(field)
        total,models=model_selection(field)
        results=defaultdict(Counter)
        sums=[0]*6
        print("q",q,"good residue models scanned",total,"parameter triples",len(models),flush=True)
        for key,witness in sorted(models.items()):
            n,k,R=key
            data=results[n,k]
            data['R']+=1
            for _,item,shift in witness.values():
                for rnd in (0,1):
                    vals=[1]+perform(q,field,key,item,shift,rnd)
                    for i,x in enumerate(vals):
                        data[i]+=x
                        sums[i]+=x
        for (n,k),data in sorted(results.items()):
            print(q,n,k,data['R'],*(data[i] for i in range(6)),flush=True)
        print("total q",q,":",*sums,flush=True)
        assert {(5,3),(6,4),(6,6),(7,5)}.issubset(results)
        assert sums[5]>0
    model=(ONE,ONE,ONE,ZERO,ZERO)
    assert smooth(model) and equation(model,ZW(-1),ZERO)==ZERO
    z=[evaluation((ZERO,ZERO,v),invariants(model)) for v in [ONE,ZW(3)]]
    assert z==[ZW(-2),ZW(-4)]
    print("Shifted centre example y^2+xy+y=x^3+x^2: Q=(-1,0), S3(0,0,1)=-2, S3(0,0,3)=-4")
    # No Q_2-rational order-two lift of T exists in this second example.
    # Such a lift would have x=-2*y and y odd, with y^2 = 5 (mod 8).
    # The ordinary point above the branch with y=1 has x=2 (mod 4).
    model=(ONE,ZERO,ZERO,ZERO,ZW(3))
    assert smooth(model) and equation(model,ZW(2),ONE).red(4)==ZERO
    assert all(equation(model,ZW(-2*y),ZW(y)).red(8)!=ZERO for y in range(8))
    z=[evaluation((ONE,ONE,v),invariants(model)) for v in [ZERO,ZW(2)]]
    assert z==[ZW(-26),ZW(-60)] and list(map(order,z))==[1,2]
    print("No order-two lift y^2+xy=x^3+3: x(Q)=2 mod 4, S3(1,1,0)=-26, S3(1,1,2)=-60")
    ramified()
    print("PASS")

if __name__=='__main__':main()
