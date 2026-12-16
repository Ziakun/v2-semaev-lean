"""Independent checks of two supplementary notes. No raw equations at e=(p^2-1)/2 are assumed."""
from pathlib import Path
import sys,csv,math
sys.path.insert(0,str(Path(__file__).resolve().parent/'finite'))
from extensions import field
from mean import mean,spectrum
from fractions import Fraction as Q
from mpmath import mp
mp.dps=65

def at_edge(p,f):
    q=p**f
    _,A,_,_,M,_,_,eta=field(p,f)
    def powk(x,j):
        r=1
        while j:
            if j&1:r=M[r][x]
            j>>=1;x=M[x][x]
        return r
    P=[powk(x,p) for x in range(q)]
    PP=[P[x] for x in P]
    counts=0
    for D in range(1,q):
        delta=powk(D,(q-1)//(p-1))
        expected={(0,0),(0,1)}
        if delta==p-1:expected={(0,0),(1,1)}
        if delta==1 and (f>=3 or (f==2 and D in (1,p-1))):expected.add((0,2))
        actual=set()
        first=M[D]
        for b in range(q):
            dims=[]
            for mu in (1,eta):
                mid=M[M[b][powk(mu,(p-1)//2)]]
                last=M[powk(mu,(p*p-1)//2)]
                n=sum(A[A[first[x]][mid[P[x]]]][last[PP[x]]]==0 for x in range(q))
                dims.append({1:0,p:1,p*p:2}[n])
                counts+=1
            actual.add(tuple(sorted(dims)))
        assert expected==actual,(p,q,D,expected,actual)
    return counts

def real(q):return mp.mpf(q.numerator)/q.denominator
def phi(q,u):
    k=mp.mpf(q)/(2*q+1)
    return sum(mp.power(q,3*(u-j))*mp.exp(-k*mp.power(q,2*(u-j))) for j in range(-12,60))
def oscillation(q):
    k=mp.mpf(q)/(2*q+1)
    r=1-mp.mpf(1)/(2*q+2)
    base=Q(q*q,2*(q*q-1))
    for a in (0,1):
        last=None
        for l in (2,4,6,8,10,12):
            x=mean(spectrum(q,l,a),q)
            if last is not None:assert base<x<last
            last=x
    for n in (4,8,12):
        for scale in (1,q):
            l=scale*q**(2*n)
            u=mp.log(l)/(2*mp.log(q))
            v=mp.power(l,mp.mpf('1.5'))*sum(mp.power(q,-3*j)*(1-k*mp.power(q,-2*j))**l for j in range(1,61))
            b=phi(q,u)
            assert abs(v-b)<mp.mpf(30)/l
            print('q',q,'l',l,'normalized main sum',mp.nstr(v,15),'periodic approximation',mp.nstr(b,15))
    assert abs(phi(q,mp.mpf(0))-phi(q,mp.mpf('0.5')))>mp.mpf('0.0001')
    # Check first Fourier coefficient of the derived periodic series by quadrature.
    c=mp.mpf('1.5')-mp.pi*1j/mp.log(q)
    a1=mp.gamma(c)/(2*mp.log(q)*k**c)
    direct=mp.quad(lambda t: phi(q,t)*mp.exp(-2j*mp.pi*t),[0,mp.mpf('.5'),1])
    assert abs(a1-direct)<mp.mpf('1e-38')
    print('first harmonic modulus',mp.nstr(abs(a1),19),'quadrature difference',mp.nstr(abs(a1-direct),3))

if __name__=='__main__':
    n=0
    for p,f in [(5,1),(5,2),(5,3),(7,1),(7,2),(11,1),(11,2),(13,1),(17,1)]:
        c=at_edge(p,f);n+=c;print('F',p**f,'kernel dimensions:',c,'OK',flush=True)
    print('rank counts',n)
    for q in (3,5,7):oscillation(q)
    print('OK')
