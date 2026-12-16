"""Direct Sylvester determinants for two quartic certificates. Python 3.10+."""
from itertools import permutations
import sympy as Q

PERMS = [(w, (-1)**sum(i>j for k, i in enumerate(w) for j in w[k+1:]))
         for w in permutations(range(4))]


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


def coeffs(x, y, c, d, b):
    # y_curve^2 = x_curve^3 + c*x_curve^2 + d*x_curve + b.
    return ((x-y)**2, -2*(x*y*(x+y)+2*c*x*y+d*(x+y)+2*b),
            (x*y-d)**2-4*b*(x+y+c))


def S4(x, y, u, v, c, d, b):
    # Fixed nominal degrees (2,2), even after specialization.
    r = coeffs(x, y, c, d, b)
    t = coeffs(u, v, c, d, b)
    matrix = [(*r, 0), (0, *r), (*t, 0), (0, *t)]
    total = 0
    for w, sign in PERMS:
        term = sign
        for row, j in zip(matrix, w):
            term *= row[j]
        total += term
    return total


def symbolic():
    s, z, c, d, R = Q.symbols('s z c d R')
    J = 4*s*(s**2+c*s+d)
    G = (s**2-d)**2
    B = (s-z)**2*G**2-2*(s*z*(s+z)+2*c*s*z+d*(s+z))*G*J+(s*z-d)**2*J**2
    L = 3*d**2+4*c*d*s+6*d*s**2-s**4
    W = 3*s**4+4*c*s**3+6*d*s**2-d**2
    f = S4(0, s, s, z, c, d, 0)
    g = S4(s, s, s, z, c, d, 0)
    require(Q.expand(f-z**2*(G*z-d*J)**2) == 0, 'branch')
    require(Q.expand(g-(s-z)**2*B) == 0, 'triple')
    require(Q.expand(g-(z-s)**3*(W**2*z-s*L**2)) == 0, 'triple, linear factor')
    print('Nominal Sylvester determinants and linear factor: OK')
    dividend = Q.cancel(G**2*B.subs(z, d*J/G))
    M, remainder = Q.div(dividend, s**2*L, s, domain=Q.ZZ[c, d])
    require(remainder == 0 and Q.expand(M*s**2*L-dividend) == 0, 'division')
    print('Exact division in ZZ[c,d][s], remainder =', remainder)
    actual = Q.Poly(M.subs(c, 3*R), s)
    target = [-5*d**6, -60*d**5*R, -(62*d+144*R**2)*d**4, -240*d**4*R,
              105*d**4, 1080*d**3*R, 300*d**3+2160*d**2*R**2,
              1104*d**2*R+1728*d*R**3, 125*d**2+1440*d*R**2,
              420*d*R, 50*d, 0, -1]
    require(actual.degree() == 12, 'degree')
    for j, value in enumerate(target):
        require(Q.expand(value-actual.nth(j)) == 0, j)
        print(f'  coeff s^{j}: {actual.nth(j)}')
    err = actual.as_expr()+5*d**6+2*(d-3*R**2)*d**4*s**2
    for (i, j, k), val in Q.Poly(err, s, R, d).terms():
        require(i >= 4 or (i >= 1 and val % 5 == 0), 'ideal')
    print('13 coefficient comparisons, congruence modulo (5s,s^4): OK')
    # First curve at p=5: c=-3,d=3. Check that no 2-cycle at
    # distance 1 exists modulo pi^5 in the branch disk.
    phi = (s*L**2/W**2).subs({c:-3, d:3})
    jet = Q.series(phi, s, 0, 5).removeO()
    cycle = Q.rem(Q.expand(jet.subs(s,jet)-s), s**5, s)
    require(cycle.coeff(s,1) == 80 and cycle.coeff(s,0) == 0, 'linear term')
    for i in range(2,5):
        x,y = Q.fraction(cycle.coeff(s,i))
        require(x % 5 == 0 and y % 5 != 0, 'higher terms')
    print('p=5 a=0 first jet:', jet, 'cycle minus s:', cycle)
    # Numeric Hensel evaluation uses the independently derived quotient.
    return Q.lambdify((s, R, d), actual.as_expr(), modules='math')


def ramified(p, e):
    # Exact quotient Z[t]/(t^e-p), no truncation unless reduce() is called.
    class O(tuple):
        def __new__(cls, x):
            if isinstance(x, int):
                x = (x,)+(0,)*(e-1)
            out = tuple.__new__(cls, x)
            require(len(out) == e, 'length')
            return out

        def __neg__(self):
            return O(-x for x in self)

        def __add__(self, other):
            return O(a+b for a, b in zip(self, O(other)))

        __radd__ = __add__

        def __sub__(self, other):
            return self+(-other)

        def __rsub__(self, other):
            return other+(-self)

        def __mul__(self, other):
            if isinstance(other, int):
                return O(a*other for a in self)
            v = [0]*e
            for i, x in enumerate(self):
                for j, y in enumerate(other):
                    v[(i+j)%e] += x*y*(p if i+j >= e else 1)
            return O(v)

        __rmul__ = __mul__

        def __pow__(self, n):
            out = O(1)
            for _ in range(n):
                out *= self
            return out

        def depth(self):
            v = float('inf')
            for i, x in enumerate(self):
                if x:
                    while x % p == 0:
                        i += e
                        x //= p
                    v = min(i, v)
            return v

        def reduce(self, h):
            return O(x % (p**max(0, (h-i+e-1)//e)) for i, x in enumerate(self))

        def inverse(self, h):
            y, k = O(pow(self[0], -1, p)), 1
            while k < h:
                k *= 2
                y = (y*(2-y*self)).reduce(k)
            require((self*y-1).depth() >= h, 'inverse')
            return y.reduce(h)

    t = O([0, 1]+[0]*(e-2))
    require(t**e == O(p), 'uniformizer')
    return O, t


def five(M):
    O, t = ramified(5, 3)
    h = 36
    def lift(f, start, loss=0):
        x = O(start)
        require(f(x).depth() >= 1+loss, 'initial digit')
        for k in range(1, h):
            ys = [x+j*t**k for j in range(5)]
            good = [y for y in ys if f(y).depth() >= k+1+loss]
            require(len(good) == 1, ('Hensel', k, good))
            x = good[0]
        return x.reduce(h)

    print('p=5, t^3=5, precision', h)
    for a in (0, 2):
        A = a*t
        R = lift(lambda x: x**3+A*x+1, -1)
        d = 3*R**2+A
        require(d[0] % 5 == 3, 'd mod 5')
        F = lambda u: M(t*u, R, d)
        for u in range(5):
            require((F(u)+5*d**4*(d**2+2*a*u**2)).depth() >= 4, 'residue')
        roots = [u for u in range(5) if F(u).depth() >= 4]
        require(roots == ([] if a == 0 else [2, 3]), 'roots')
        require(all((-4*d[0]**4*a*u) % 5 for u in roots), 'simple roots')
        print('  a=', a, 'R=', R, 'roots=', roots)
        for j in range(1, 5):
            u = lift(F, j, 3) if j in roots else O(j)
            s = (t*u).reduce(h)
            J = 4*s*(s**2+3*R*s+d)
            G = (s**2-d)**2
            z = (d*J*G.inverse(h)).reduce(h)
            require((G*z-d*J).depth() >= h and (s-z).depth() == 1, 'output')
            x, y = (R+s).reduce(h), (R+z).reduce(h)
            # Use original, untranslated cubic, constant term 1.
            inputs = [(R,x,x,y), (x,x,x,y), (y,y,y,x), (R,y,y,x)]
            vs = [min(h, S4(*row, 0, A, 1).depth()) for row in inputs]
            require(vs[0] == h, 'translated branch determinant')
            if j in roots:
                require(vs == [h]*4, ('Hensel determinants', vs))
                print('    lifted x=', x, 'y=', y)
            else:
                require(vs[1] == 7, ('nonroot', vs))
            print('    u mod 5 =', j, 'capped determinants', vs)
    x, y = -1+t, 4+7*t-t**2
    v = [S4(w,w,w,z,0,2*t,1) for w,z in ((x,y), (y,x))]
    print('  exact determinants', v)
    print('  depths', [w.depth() for w in v])
    require([w.depth() for w in v] == [8, 9], 'example')


def three():
    O, t = ramified(3, 2)
    print('p=3, t^2=3, S4(s,s,s,0) at s=t,t^2')
    for c in [O(0), -t]:
        v = [S4(s,s,s,O(0),c,1,0) for s in (t,t**2)]
        print('  c=', c, 'exact determinants', v, 'depths', [x.depth() for x in v])
        require([x.depth() for x in v] ==
                [8 if c == O(0) else float('inf'), 12], 'p3')
    # Mod t^6, a repeat of order 1 or 2 must meet the same center z.
    # A necessary condition for v(S4)>=12 is W(s)^2*z=s*L(s)^2 mod t^6.
    disk = [O((3*i, j)) for i in range(9) for j in range(27)]
    for c in [O(0), -t]:
        targets = {1: set(), 2: set()}
        for s in disk:
            L = 3+4*c*s+6*s**2-s**4
            W = 3*s**4+4*c*s**3+6*s**2-1
            z = (s*L**2*(W**2).inverse(6)).reduce(6)
            r = (s-z).depth()
            if r in targets:
                targets[r].add(z)
        print('  c=', c, 'possible targets mod t^6, r=1,2:',
              sorted(targets[1]), sorted(targets[2]))
        require(bool(targets[1] & targets[2]) == (c == -t), 'common target')


def common_outputs():
    # Detect p=3 at h=8. For all s,r,z in the branch disk, S4(s,s,r,z)
    # has ordinary degree >=4 in s,r,z. Thus 5 digits suffice.
    O, t = ramified(3, 2)
    disk = [O((3*i, j)) for i in range(9) for j in range(9)]
    pairs = [(s, r) for s in disk for r in disk if (s-r).depth() == 2]
    exits = {r: [z for z in disk if (r-z).depth() == 1] for r in disk}
    for c in (O(0), -t):
        # For every s,r,z, S4(s,s,r,z)=(r-z)^2 * dot(V[s], D[r,z]).
        V, D = {}, {}
        for s in disk:
            G, J = (s**2-1)**2, 4*s*(s**2+c*s+1)
            V[s] = (G**2, G*J, J**2)
            for z in exits[s]:
                D[s,z] = coeffs(s,z,c,1,0)

        def zeros(s, r, z):
            w0, w1 = 0, 0
            for (x0,x1),(y0,y1) in zip(V[s], D[r,z]):
                w0 += x0*y0+3*x1*y1
                w1 += x0*y1+x1*y0
            return w0 % 27 == 0 and w1 % 27 == 0

        tested, successes, first = 0, 0, None
        for s,r in pairs:
            for z in exits[r]:
                tested += 1
                if zeros(s,r,z) and zeros(r,s,z):
                    successes += 1
                    if first is None:
                        first = (s,r,z)
        require(tested == 78732, 'number tested')
        require((successes == 0) == (c == O(0)), 'p3 h8 common exits')
        print('  p=3 h=8 c=', c, 'tested', tested, 'common exits', successes)
        if first:
            s,r,z = first
            values = [S4(a,a,b,z,c,1,0).depth() for a,b in [(s,r),(r,s)]]
            require(min(values) >= 8, 'p3 h8 direct')
            print('    witness s,r,z=', first, 'direct determinant depths', values)


if __name__ == '__main__':
    evaluator = symbolic()
    five(evaluator)
    three()
    common_outputs()
    print('OK')
