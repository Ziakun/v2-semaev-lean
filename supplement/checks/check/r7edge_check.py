"""Independent audit of the orbit weights and masses in section 8.
Python >=3.9, no external dependencies. All coordinates are grouped only by
identical order and depth. The state is the image of a mark under all
filtered endomorphisms, computed without assuming a first-digit rule.
"""
from collections import Counter
from math import prod

def run(p,f,a,h):
    e=p-1
    def order(d):return max(0,(h-d+e-1)//e)
    # Each block is (depth of generator, order exponent, multiplicity).
    free=[(1,order(1),f-1)]+[(d,order(d),f) for d in range(2,p)]+[(p,order(p),1)]
    blocks=([(1,1,1)] if h>1 else [])+[(d,n,m) for d,n,m in free if n*m]
    assert sum(n*m for d,n,m in blocks)==f*(h-1)
    widths=tuple(min(n,a) for d,n,m in blocks)
    total=p**sum(b*m for b,(_,_,m) in zip(widths,blocks))

    # Scan coefficients of maps one digit at a time, checking both the
    # additive order and the depth of every nonzero image of a generator.
    def allowed(I,J):
        d,n,_=I;D,N,_=J
        for r in range(N):
            if r+n<N:continue
            if all(D+e*(r+k)>=d+e*k for k in range(n) if r+k<N):return r
        return N
    def image(I,k):
        return tuple(min(b,k+allowed(I,J)) for b,J in zip(widths,blocks))
    def meet(X,Y):return tuple(min(x,y) for x,y in zip(X,Y))
    states={widths:1}
    for I,b in zip(blocks,widths):
        # Minimum coordinate valuation k within the block, including zero.
        m=I[-1]
        moves=[(image(I,k),p**((b-k)*m)-p**((b-k-1)*m)) for k in range(b)]
        current=Counter(states)
        for old,cnt in states.items():
            for im,weight in moves:current[meet(old,im)]+=cnt*weight
        states=current
    assert sum(states.values())==total

    # Independently assign the predicted cardinality to each proposed pivot.
    def expect(sig,n):
        assert states.pop(sig,None)==n,(p,f,a,h,sig,n)
    norbits=len(states)
    if h<=p:
        expect(widths,1)
        for i in range(1,h):
            pivot=next(B for B in blocks if B[0]==i)
            expect(image(pivot,0),(p**f-1)*p**(f*(h-1-i)))
        assert not states and norbits==h
        return norbits,total
    T=image(blocks[0],0)
    for torsion in (False,True):
        l=h-e if torsion else h
        digits=sorted((k,d,B) for B in blocks[1:] for d,n,m in [B] for k in range(a) if e*k+d<l)
        N=sum(B[-1] for k,d,B in digits)
        w=(p-1)*total//p**(1+N) if torsion else 1
        sig=T if torsion else widths
        expect(sig,w)
        tail=1
        for k,d,B in reversed(digits):
            if torsion and (k,d)==(0,1):continue
            extra=p if (k,d)==(0,1) else 1
            expect(meet(sig,image(B,k)),w*tail*(p**B[-1]-1)*extra)
            tail*=p**B[-1]
    assert not states
    return norbits,total

if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without -O')
    levels=orbits=cases=0
    largest=0
    for p in (3,5,7,11,13,17,19):
        report=Counter()
        for f in ((1,2,3,5) if p<=7 else (1,2)):
            for a in sorted({1,f}):
                counts=[]
                cases+=1
                for h in range(1,(p-1)*(a+1)+4):
                    n,size=run(p,f,a,h)
                    largest=max(largest,size)
                    counts.append(n)
                    report['levels']+=1
                    report['orbit_masses']+=n
                    levels+=1
                    orbits+=n
                assert counts==sorted(counts)
                assert counts[-3]<counts[-2]==counts[-1]
                assert counts[-1]==2*(1+a*(p-1+(f>1)))-(f>1)
        print('p',p,dict(report),flush=True)
    print('Cases',cases,'levels',levels,'orbit masses',orbits,'largest module',largest)
    print('PASS')
