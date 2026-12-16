"""Extension-field check, built from field operations. No third-party package.
Elements use base-p digits of polynomials of degree < f, constant term first.
Infinity is represented by None for points, and q for the abscissa.
"""
from csv import writer
from itertools import product
from math import lcm
from crosscheck import labels,trace_count,factor
from small import decode

def field(p,f):
    q=p**f
    powers=[p**i for i in range(f)]
    elements=[[(z//j)%p for j in powers] for z in range(q)]
    def encode(d):return sum((x%p)*j for x,j in zip(d,powers))
    A=[[encode([a+b for a,b in zip(x,y)]) for y in elements] for x in elements]
    N=[u.index(0) for u in A]
    D=[[row[i] for i in N] for row in A]
    packed=[sum(u*(p*p*f)**i for i,u in enumerate(x)) for x in elements]
    b=p*p*f
    assert b>f*(p-1)**2
    pairs=[[x*y for y in packed] for x in packed]
    for j in range(1,q):
        c=elements[j]
        def reduce(x):
            u=[(x//(b**i))%b for i in range(2*f-1)]
            for i in range(2*f-2,f-1,-1):
                for l,z in enumerate(c):u[i-f+l]-=u[i]*z
            return encode(u)
        M=[];I=[0]
        # The quotient by a monic polynomial is a field iff every
        # nonzero element has an inverse. Reject any other modulus.
        for i,row in enumerate(pairs):
            v=[reduce(x) for x in row]
            M.append(v)
            if i==0:continue
            if 1 not in v:break
            I.append(v.index(1))
        if len(I)<q:continue
        assert all(M[i][I[i]]==1 for i in range(1,q))
        R=[None]*q
        for i in range(q):R[M[i][i]]=i
        eta=R.index(None)
        return j,A,D,N,M,I,R,eta
    raise ValueError('irreducible polynomial not found')

def model_orbits(p,q,A,D,N,M):
    def flat_v(a,b,c):return a*q*q+b*q+c
    marked=bytearray(q**3 if p==3 else q*q)
    S=[M[i][i] for i in range(q)]
    C=[M[S[i]][i] for i in range(q)]
    vals=range(q)
    axes=vals if p==3 else (0,)
    for a,b,c in product(axes,vals,vals):
        index=flat_v(a,b,c)
        if marked[index]:continue
        # discriminant of g=X^3+aX^2+bX+c, evaluated in the prime subfield
        h=A[M[S[a]][S[b]]][M[18%p][M[a][M[b][c]]]]
        h=D[D[D[h][M[4%p][C[b]]]][M[4%p][M[C[a]][c]]]][M[27%p][S[c]]]
        if not h:continue
        w=0
        for d in range(1,q):
            u,v,z=M[a][d],M[b][S[d]],M[c][C[d]]
            for t in axes: # d³ g((X-t)/d), t=0 except in characteristic 3
                B=D[v][M[2][M[u][t]]]
                F=D[A[z][M[u][S[t]]]][A[C[t]][M[v][t]]]
                n=flat_v(u,B,F)
                if marked[n]==0:
                    w+=1;marked[n]=1
        assert w>0 and marked[index]
        yield (a,b,c),w
    assert sum(marked)==(q*q if p==3 else q)*(q-1)

def experiment(p,f,out):
    q=p**f
    mod,A,D,N,M,I,R,eta=field(p,f)
    vals=range(q)
    sq=[M[i][i] for i in vals]
    idx=0
    targets={};models=pairs=0
    for (a,b,c),weight in model_orbits(p,q,A,D,N,M):
        models+=weight
        def g(x):return A[M[A[M[A[x][a]][x]][b]][x]][c]
        rhs=[g(x) for x in vals]
        def derivative(x):return A[A[M[3%p][sq[x]]][M[2][M[a][x]]]][b]
        def side(d):
            # Work directly with d*y²=g(x), without changing x.
            lifts=[R[M[I[d]][u]] for u in rhs]
            pts=[(x,y) for x,y in enumerate(lifts) if y is not None]
            m=1+sum(1+(y!=0) for x,y in pts)
            assert (m-q-1)**2<=4*q
            def add(P,Q):
                if P is None:return Q
                if Q is None:return P
                x,y=P;u,v=Q
                if x!=u:s=M[D[y][v]][I[D[x][u]]]
                elif y!=v or y==0:return None
                else:s=M[derivative(x)][I[M[d][M[2][y]]]]
                z=D[D[D[M[d][sq[s]]][a]][x]][u]
                t=D[M[s][D[x][z]]][y]
                assert M[d][sq[t]]==rhs[z]
                return z,t
            def mul(P,k):
                T=None
                while k:
                    if k%2:T=add(T,P)
                    k//=2
                    if k:P=add(P,P)
                return T
            def order(P):
                U=P
                for i in range(1,m+1):
                    if U is None:return i
                    U=add(U,P)
                raise ValueError('no finite order')
            orders={P:order(P) for P in pts}
            v=lcm(*orders.values());u=m//v
            assert m==u*v and v%u==0 and (q-1)%u==0
            X=next((P for P in pts if orders[P]==v),None)
            Y=None
            if u>1:
                inner={mul(X,j)[0] for j in range(1,v)}
                Y=next(P for P in pts if orders[P]==u and
                    all(mul(P,u//l)[0] not in inner for l,_ in factor(u)))
            def absc(P):return q if P is None else P[0]
            bases=[];todo=[(X,Y)];seen=set()
            while todo:
                B,C=todo.pop()
                pair=(absc(mul(B,v//2)) if v%2==0 else q,
                      absc(mul(C,u//2)) if u%2==0 else q)
                if pair in seen:continue
                seen.add(pair)
                tab=[absc(add(mul(B,i),mul(C,j))) for i in range(v) for j in range(u)]
                assert tab[0]==q and tab.count(q)==1
                bases.append(tab)
                if u%2==0:
                    todo.append((B,add(C,mul(B,v//u))))
                    if v//u%2==1:todo.append((add(B,C),C))
            assert len(bases)==(1 if u%2 else 6 if (v//u)%2 else 2)
            return m,u,bases
        (m,u,bs),(n,v,cs)=sorted([side(1),side(eta)],key=lambda x:x[:2])
        assert m+n==2*q+2
        key=m,u,n,v
        def s3(x,y,z):
            lhs=sq[A[M[x][y]][D[M[z][A[x][y]]][b]]]
            return D[lhs][M[4%p][M[A[A[A[x][y]][z]][a]][A[M[M[x][y]][z]][c]]]]
        def fibre(x,y):
            # Interpolate the quadratic from its values at 0,1,-1.
            g0,g1,gm=s3(x,y,0),s3(x,y,1),s3(x,y,N[1])
            c2=D[M[A[g1][gm]][I[2]]][g0]
            c1=M[D[g1][gm]][I[2]]
            assert c2==sq[D[x][y]]
            if not c2:
                if not c1:
                    assert g0
                    return ()
                return (M[N[g0]][I[c1]],)
            disc=D[sq[c1]][M[4%p][M[c2][g0]]]
            if R[disc] is None:return ()
            d=I[M[2][c2]]
            return tuple(sorted({M[A[N[c1]][R[disc]]][d],M[D[N[c1]][R[disc]]][d]}))
        F=[[()]*q for _ in vals]
        for x in vals:
            for y in range(x,q):
                roots=fibre(x,y)
                assert all(s3(x,y,z)==0 for z in roots)
                F[x][y]=F[y][x]=roots
        assert decode(F)==key
        if key not in targets:targets[key]=(F,bs[0],cs[0],idx)
        T,B,C,anchor=targets[key]
        for U,V in product(bs,cs):
            perm=dict(zip(U+V,B+C))
            if all(perm[i]==j for i,j in zip(U+V,B+C)):break
        else:raise ValueError('incompatible bases')
        assert perm[q]==q and sorted(perm.values())==list(range(q+1))
        for i in vals:
            for j in vals:
                assert tuple(sorted(perm[x] for x in F[i][j]))==T[perm[i]][perm[j]]
        out.writerow((q,idx,a,b,c,weight,*key,anchor,' '.join(str(perm[i]) for i in vals)))
        idx+=1;pairs+=q*q
    assert set(targets)==labels(p,f)
    normal,ss,extra=trace_count(p,f)
    assert len(targets)==normal+ss
    return q,p,f,mod,eta,idx,models,normal,ss,len(targets),normal+ss+extra,pairs

def run():
    with open('extensions.csv','w',newline='') as tab,open('extension_permutations.csv','w',newline='') as cert:
        out=writer(tab);defs=writer(cert)
        out.writerow(['q','p','f','modulus_code','nonsquare','reps','models','ordinary_pairs','ss_pairs','types','unramified_predicted','pair_fibres'])
        defs.writerow(['q','model','a','b','c','weight','m','u','n','v','anchor','permutation'])
        data=[]
        for p,f in [(3,2),(5,2),(3,3),(7,2),(3,4),(11,2),(5,3)]:
            row=experiment(p,f,defs)
            out.writerow(row);print(*row,flush=True);data.append(row)
        print('Total reps, models, types, fibres:',*(sum(row[i] for row in data) for i in (5,6,9,11)))
if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    run()

