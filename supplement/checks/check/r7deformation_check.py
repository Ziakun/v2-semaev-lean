"""Dual-number test for the ordinary derivative in section 5.
Standard library only. No imports from the other tests.
Characteristic 3 uses the normal form y^2=x^3+x^2+c, c nonzero.
The short models in other characteristics are grouped by scaling.
"""
from collections import Counter
from itertools import product

def field(p,f):
    q=p**f
    def pack(a):return sum((v%p)*p**i for i,v in enumerate(a))
    digits=[[a//(p**i)%p for i in range(f)] for a in range(q)]
    add=[[pack([u+v for u,v in zip(x,y)]) for y in digits] for x in digits]
    neg=[r.index(0) for r in add]
    def matrix(c):
        rows=[]
        for i,x in enumerate(digits):
            row=[]
            for y in digits:
                t=[0]*(2*f-1)
                for j,u in enumerate(x):
                    for k,v in enumerate(y):t[j+k]+=u*v
                for j in range(2*f-2,f-1,-1):
                    for k,b in enumerate(c):t[j-f+k]-=t[j]*b
                row.append(pack(t[:f]))
            if i and 1 not in row:return None
            rows.append(row)
        return rows
    for z in range(1,q):
        if z%p==0:continue
        rows=matrix(digits[z])
        if rows:
            inv=[0]+[r.index(1) for r in rows[1:]]
            assert all(rows[i][inv[i]]==1 for i in range(1,q))
            return add,neg,rows,inv
    raise RuntimeError('No irreducible polynomial')

def run(p,f):
    q=p**f
    A,neg,M,inv=field(p,f)
    def sub(x,y):return A[x][neg[y]]
    sq=[M[x][x] for x in range(q)]
    cube=[M[x][sq[x]] for x in range(q)]
    roots={s:x for x,s in enumerate(sq)}
    def models():
        if p==3:
            for c in range(1,q):yield 1,0,c,1
            return
        seen=set()
        for b,c in product(range(q),repeat=2):
            if (b,c) in seen or not A[M[4%p][cube[b]]][M[27%p][sq[c]]]:continue
            orbit={(M[b][sq[sq[u]]],M[c][sq[cube[u]]]) for u in range(1,q)}
            assert not (seen & orbit)
            seen.update(orbit)
            yield 0,b,c,len(orbit)
        assert len(seen)==q*(q-1)
    count=Counter()
    for a,b,c,weight in models():
        rhs=[A[A[A[cube[x]][M[a][sq[x]]]][M[b][x]]][c] for x in range(q)]
        points=[(x,roots[y]) for x,y in enumerate(rhs) if y in roots]
        order=1+sum(1+int(y!=0) for x,y in points)
        assert (order-q-1)**2<=4*q
        if order%p:continue
        m=order;power=0
        while m%p==0:m//=p;power+=1
        N=p**power
        assert power<=f
        def slope(x,y,u,v):
            if x!=u:return M[sub(v,y)][inv[sub(u,x)]]
            assert y==v and y
            return M[A[A[M[3%p][sq[x]]][M[M[2][a]][x]]][b]][inv[M[2][y]]]
        def add(P,Q):
            if P is None:return Q
            if Q is None:return P
            x,y=P;u,v=Q
            if x==u and A[y][v]==0:return None
            s=slope(x,y,u,v)
            z=sub(sub(sub(sq[s],a),x),u)
            t=sub(M[s][sub(x,z)],y)
            assert rhs[z]==sq[t]
            return z,t
        def mul(k,P):
            R=None
            while k:
                if k%2:R=add(R,P)
                k//=2
                if k:P=add(P,P)
            return R
        P=next(T for Q in points if (T:=mul(m,Q)) and mul(N//p,T) is not None)
        assert mul(N,P) is None and P[1]!=0
        def derivative(db,dc):
            # Differentiate y^2=x^3+ax^2+(b+epsilon db)x+c+epsilon dc.
            x,y=P
            dy=M[A[M[x][db]][dc]][inv[M[2][y]]]
            base=x,y,0,dy
            def compose(U,V):
                x,y,dx,dy=U;u,v,du,dv=V
                s=slope(x,y,u,v)
                if x==u:
                    assert U==V
                    D=A[M[6%p][x]][M[2][a]]
                    ds=M[sub(A[M[D][dx]][db],M[s][M[2][dy]])][inv[M[2][y]]]
                else:
                    ds=M[sub(sub(dv,dy),M[s][sub(du,dx)])][inv[sub(u,x)]]
                z=sub(sub(sub(sq[s],a),x),u)
                dz=sub(sub(M[M[2][s]][ds],dx),du)
                t=sub(M[s][sub(x,z)],y)
                dt=sub(A[M[ds][sub(x,z)]][M[s][sub(dx,dz)]],dy)
                assert sq[t]==rhs[z] and t!=0
                # Independently verify the linearised curve equation.
                gp=A[A[M[3%p][sq[z]]][M[M[2][a]][z]]][b]
                assert M[M[2][t]][dt]==A[A[M[gp][dz]][M[db][z]]][dc]
                return z,t,dz,dt
            U=base
            for bit in bin((N-1)//2)[3:]:
                U=compose(U,U)
                if bit=='1':U=compose(U,base)
            V=compose(U,base)
            assert U[0]==V[0] and U[1]==neg[V[1]]
            return sub(U[2],V[2])
        db=derivative(1,0);dc=derivative(0,1)
        assert db or dc
        if p==3:assert dc
        else:
            # The infinitesimal scaling direction must lie in the kernel.
            assert A[M[db][M[4%p][b]]][M[dc][M[6%p][c]]]==0
        count['representatives']+=1
        count['weighted']+=weight
        count['a='+str(power)]+=1
    assert count['a='+str(f)]>0
    return count

if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without -O')
    total=Counter()
    for p,f in [(3,i) for i in range(1,6)]+[(p,f) for p in (5,7,11,13) for f in (1,2)]+[(5,3)]:
        result=run(p,f)
        print('p',p,'f',f,dict(result),flush=True)
        total.update(result)
    print('PASS',dict(total))
