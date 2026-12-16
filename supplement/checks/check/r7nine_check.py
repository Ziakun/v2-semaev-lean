"""Finite diagnostic for the two q=3 reconstruction arguments in section 9.

Abstract groups, not curves. A filtered group of order 27 has elements a*u+x,
0 <= a < 3, x in D of order 9, 3u=c in D. The depth grid has three visible layers.
Check the logical implications using only first-shell isometries and incidences.
No external dependencies. Run with Python 3.10+ and assertions enabled.
"""
import itertools as it
from collections import Counter

assert __debug__
D = range(9)
I = range(3)
indices = tuple(it.product(D, repeat=2))
perms = list(it.permutations(I))
isom = [tuple(p[x % 3] + 3 * r[x % 3][x // 3] for x in D)
        for p in perms for r in it.product(perms, repeat=3)]
assert len(set(isom)) == 1296
caps3 = list(it.product(range(14), repeat=3))
caps4 = list(it.combinations_with_replacement(range(14), 4))

class Model:
    def __init__(self, elementary, c):
        self.c = c
        self.name = ('E' if elementary else 'C') + str(c)
        # D is either C3 x C3 or C9. Its last layer is 3Z/9Z as a set.
        def add(x, y):
            if not elementary:
                return (x + y) % 9
            return (x+y) % 3 + 3 * ((x//3 + y//3) % 3)
        self.A = [[add(x, y) for y in D] for x in D]
        self.N = [r.index(0) for r in self.A]
        def group(x, y):
            a, z = divmod(x, 9)
            b, w = divmod(y, 9)
            return (a+b) % 3 * 9 + add(add(z, w), c if a+b >= 3 else 0)
        G = range(27)
        S = [[group(x, y) for y in G] for x in G]
        assert all(S[S[x][y]][z] == S[x][S[y][z]] for x,y,z in it.product(G,repeat=3))
        neg = [r.index(0) for r in S]
        self.reps = list(range(9, 18)) + [x for x in D if x <= neg[x]]
        self.orbits = [self.reps.index(min(x,neg[x])) for x in G]
        self.deep = self.reps[9:]
        # j is depth minus initial nu, capped at three.
        j = [0 if x >= 9 else 1 if x % 3 else 2 if x else 3 for x in G]
        def evaluate(row, cap):
            x, *rest = [self.reps[i] for i in row]
            z = [x]
            for y in rest:
                z = [S[w][a] for w in z for a in (y,neg[y])]
            return min(cap, sum(j[w] for w in z))
        # At h=4nu+3 the ternary cap becomes 3, after subtracting 4nu.
        self.t = [[[evaluate((x,y,z),3) for z in range(14)] for y in range(14)] for x in range(14)]
        self.f = []
        # At nu=1/2, d=7/2, h=8 the quartic cap becomes 4 after subtracting 4.
        # Truncation of a single depth at j=3 cannot change this cap: when
        # any leading sum vanishes there are at least two vanishing labels.
        if c % 3 == 0:
            self.f = {row:evaluate(row,4) for row in caps4}
        self.root = [[self.t[x][y][:9].index(3) for y in D] for x in D]
        assert all(self.t[x][y][:9].count(3)==1 for x,y in indices)
        # Deeper abscissa outputs in this direction, as bitsets.
        self.z = [[sum(1<<k for k,w in enumerate(self.t[x][y][9:]) if w==3)
                   for y in D] for x in D]
        # Deeper quartic outputs at depth j=1. Use all deeper outputs in target.
        self.zz = {}
        if self.f:
            for x,y,z in it.product(D,repeat=3):
                self.zz[x,y,z]=sum(1<<(k-9) for k in range(9,14)
                     if self.f[tuple(sorted([x,y,z,k]))]==4)
        self.exponent = 1
        g = list(G)
        while any(g):
            g=[S[x][S[x][x]] for x in g]
            self.exponent *= 3

def additive(X,Y,g):
    return g[0]==0 and all(g[X.A[x][y]] == Y.A[g[x]][g[y]] for x,y in indices)

def test3(X,Y):
    C=Counter(pairs=1)
    # The equation on three shell inputs has a unique third output per pair.
    # Fix chart 0 and the image of the basepoint in chart 1. The other maps
    # are then forced by the rows and columns through the basepoint.
    for f in isom:
        for b in D:
            C['candidate']+=1
            k=[0]*9
            for x in D:
                k[X.root[x][0]]=Y.root[f[x]][b]
            h=[Y.root[f[0]].index(k[X.root[0][y]]) for y in D]
            if any(Y.root[f[x]][h[y]] != k[X.root[x][y]] for x,y in indices):
                continue
            C['shell']+=1
            fs=(f,h,k)
            # Test the two source pairs with a common deeper output X(t).
            # A different direction cannot complete a difference of j=1 to
            # this precision. The test never prescribes the target centre.
            witness = True
            for i,j in it.permutations(I,2):
                for t in D:
                    if t%3 and not (Y.z[fs[i][t]][fs[j][0]] &
                                    Y.z[fs[i][X.N[t]]][fs[j][0]]):
                        witness=False
            g=[Y.A[f[x]][Y.N[f[0]]] for x in D]
            assert additive(X,Y,g)
            assert all(F[x]==Y.A[F[0]][g[x]] for F in fs for x in D)
            compatible = len({F[0]%3 for F in fs}) == 1
            assert compatible==witness
            if not witness:continue
            C['overlap']+=1
            ext=[[ *F, *(Y.orbits[g[x]] for x in X.deep) ] for F in fs]
            a,b1,c=ext
            assert all(X.t[x][y][z] == Y.t[a[x]][b1[y]][c[z]] for x,y,z in caps3)
            C['caps']+=len(caps3)
    predicted=27*sum(additive(X,Y,g) and g[X.c]%3==Y.c%3 for g in isom if not g[0])
    assert predicted == C['overlap']
    return C

def test4(X,Y):
    C=Counter(pairs=1)
    # Collect source shell triples with a common noncentral deep output
    # having j=1. No predicted target map on the deep part is used here.
    rows=[[row for row,mask in X.zz.items() if mask>>k&1]
          for k,z in enumerate(X.deep) if z%3]
    assert len(rows)==3 and all(len(row)==162 for row in rows)
    for f in isom:
        C['candidate']+=1
        ok=True
        for row in rows:
            mask=31
            for x,y,z in row:
                mask &= Y.zz[f[x],f[y],f[z]]
                if not mask:break
            if not mask:
                ok=False
                break
        g=[Y.A[f[x]][Y.N[f[0]]] for x in D]
        b=f[0]
        relation=g[X.c]==Y.A[Y.c][Y.A[b][Y.A[b][b]]]
        assert ok==(additive(X,Y,g) and relation)
        if not ok:continue
        C['full']+=1
        F=[*f, *(Y.orbits[g[x]] for x in X.deep)]
        assert all(X.f[row]==Y.f[tuple(sorted(F[x] for x in row))] for row in caps4)
        C['caps']+=len(caps4)
    return C

if __name__=='__main__':
    models=[Model(e,c) for e in (False,True) for c in (0,1,3)]
    print('Ternary, source target exponents shell overlap')
    total=Counter()
    for X,Y in it.product(models,repeat=2):
        q=test3(X,Y)
        total+=q
        print(X.name,Y.name,X.exponent,Y.exponent,q['shell'],q['overlap'])
        if X.name=='E0' and Y.name=='E3':
            assert X.exponent!=Y.exponent and q['overlap']
    print('Ternary totals',dict(total))
    print('Quartic, source target exponents full')
    total=Counter()
    for X,Y in it.product([m for m in models if m.f],repeat=2):
        q=test4(X,Y)
        total+=q
        print(X.name,Y.name,X.exponent,Y.exponent,q['full'])
        if X.name=='E0' and Y.name=='E3':
            assert X.exponent!=Y.exponent and not q['full']
    print('Quartic totals',dict(total))
    print('PASS')
