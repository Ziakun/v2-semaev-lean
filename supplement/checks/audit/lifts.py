"""Finite audit for V2 at precision p^2, including p=3. Python 3.10+.

Run from an output directory: python3 -E -B /path/to/lifts.py > lifts.log
Only the standard library is used. A, B, C denote a2, a4, a6 in this module.
"""
import csv
import sys
from collections import Counter
from itertools import product

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
HEADER = ("p", "abs_trace", "all_good", "trace_models", "p_models", "lifts",
          "p_torsion_lifts")


def cubic(x, abc):
    a, b, c = abc
    return ((x + a)*x + b)*x + c


def disc(abc):
    a, b, c = abc
    return a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c + 18*a*b*c


def twist(abc, d, modulus):
    a, b, c = abc
    return (d*a % modulus, d**2*b % modulus, d**3*c % modulus)


def residue_group(abc, p, roots):
    pts = [(x, roots[cubic(x, abc) % p]) for x in range(p)
           if cubic(x, abc) % p in roots]
    return 1 + sum(2 if y else 1 for x, y in pts), pts


def add(P, Q, abc, modulus):
    """Chord and tangent where the slope has unit denominator."""
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    a, b, _ = abc
    if x != u:
        slope = (v-y)*pow(u-x, -1, modulus) % modulus
    elif (y+v) % modulus == 0:
        # Only used in the residue group when clearing the cofactor.
        return None
    else:
        assert y == v
        slope = (3*x*x + 2*a*x + b)*pow(2*y, -1, modulus) % modulus
    xx = (slope*slope - a - x - u) % modulus
    yy = (slope*(x-xx) - y) % modulus
    assert (yy*yy - cubic(xx, abc)) % modulus == 0
    return xx, yy


def generator(abc, p, order, points):
    assert order % p == 0 and order % (p*p) != 0
    for Q in points:
        P = None
        for _ in range(order//p):
            P = add(P, Q, abc, p)
        if P is None:
            continue
        # One nonzero p-torsion point. Certify directly via the group law.
        assert P[1] != 0
        R = None
        for _ in range(p):
            R = add(R, P, abc, p)
        assert R is None
        return P
    raise AssertionError("No generator of the residual p-part")


def via_abscissas(x, y0, abc, p):
    """At fixed x, lift y uniquely, then add the lifted point repeatedly."""
    mod = p*p
    assert (cubic(x, abc) - y0*y0) % p == 0 and y0 % p
    delta = ((cubic(x, abc) - y0*y0)//p)*pow(2*y0, -1, p) % p
    y = y0 + p*delta
    assert (y*y - cubic(x, abc)) % mod == 0
    P = (x, y)
    Q = P
    for _ in range(1, (p-1)//2):
        Q = add(Q, P, abc, mod)
        assert Q is not None
    R = add(Q, P, abc, mod)
    assert R is not None
    assert (Q[0]-R[0]) % p == (Q[1]+R[1]) % p == 0
    return (Q[0]-R[0]) % mod


def via_division_polynomials(x, abc, p):
    """Independent x-only test. D[n] = psi_n for odd n, psi_n/(2y) for even n."""
    mod = p*p
    a, b, c = abc
    b2, b4, b6, b8 = 4*a, 2*b, 4*c, 4*a*c-b*b
    yy4 = 4*cubic(x, abc) % mod
    assert yy4 % p
    yy16 = yy4*yy4 % mod
    D = [0, 1, 1, (3*x**4 + b2*x**3 + 3*b4*x*x + 3*b6*x + b8) % mod,
         (2*x**6 + b2*x**5 + 5*b4*x**4 + 10*b6*x**3 + 10*b8*x*x
          + (b2*b8-b4*b6)*x + b4*b8-b6**2) % mod]
    for n in range(5, p+1):
        k = n//2
        if n % 2:
            left = D[k+2]*D[k]**3
            right = D[k-1]*D[k+1]**3
            value = left - yy16*right if k % 2 else yy16*left - right
        else:
            value = D[k]*(D[k+2]*D[k-1]**2 - D[k-2]*D[k+1]**2)
        D.append(value % mod)
    m = (p-1)//2
    # Exactly one of m, m+1 is even.
    denom = (D[m]*D[m+1])**2*yy4 % mod
    assert denom % p
    return D[p], denom


def evaluate(abc, P, p):
    x, y = P
    dx = via_abscissas(x, y, abc, p)
    psi, den = via_division_polynomials(x, abc, p)
    assert dx % p == psi % p == 0
    assert (dx == 0) == (psi == 0)
    assert (dx*den - psi) % (p*p) == 0
    return dx//p, psi//p


def lift_family(base, P, d, p):
    """All coefficient lifts, on the selected side with fixed twist unit d."""
    start = 0 if p == 3 else 1
    axes = (range(p) if p == 3 else (0,), range(p), range(p))

    def ev(h):
        abc = tuple(t + p*i for t, i in zip(base, h))
        return evaluate(twist(abc, d, p*p), P, p)

    orig = ev((0, 0, 0))
    grad = [[0, 0, 0], [0, 0, 0]]
    for axis in range(start, 3):
        val = ev(tuple(int(i == axis) for i in range(3)))
        for k in range(2):
            grad[k][axis] = (val[k]-orig[k]) % p
    assert all(any(row) for row in grad)
    # Infinitesimal scaling, plus x-translation at p=3, preserve the model
    # up to isomorphism. The two obstructions kill these tangent directions.
    a, b, c = base
    for u, v, w in grad:
        assert (2*a*u + 4*b*v + 6*c*w) % p == 0
        if p == 3:
            assert a % p and w % p
            assert (2*a*v + b*w) % p == 0
    hist = [[0]*p, [0]*p]
    total = 0
    for h in product(*axes):
        val = ev(h)
        total += 1
        for k in range(2):
            assert val[k] == (orig[k] + sum(i*j for i, j in zip(h, grad[k]))) % p
            hist[k][val[k]] += 1
    assert total == p**(3-start)
    assert all(all(freq*p == total for freq in row) for row in hist)
    return total, hist[0][0]


def run(p):
    roots = {i*i % p: i for i in range(p)}
    ns = next(i for i in range(2, p) if i not in roots)
    good = Counter()
    results = Counter()
    for base in product(range(p) if p == 3 else (0,), range(p), range(p)):
        if disc(base) % p == 0:
            continue
        size, pts = residue_group(base, p, roots)
        t = abs(p+1-size)
        good[t] += 1
        alt = twist(base, ns, p)
        n, qs = residue_group(alt, p, roots)
        assert size+n == 2*p+2
        assert not (size % p == 0 and n % p == 0)
        if size % p == 0:
            P, d = generator(base, p, size, pts), 1
        elif n % p == 0:
            P, d = generator(alt, p, n, qs), ns
        else:
            continue
        total, ok = lift_family(base, P, d, p)
        results[t, 0] += 1
        results[t, 1] += total
        results[t, 2] += ok
    assert sum(good.values()) == (18 if p == 3 else p*(p-1))
    rows = []
    for t in sorted(good):
        if results[t, 0]:
            assert good[t] == results[t, 0]
            rows.append([p, t, sum(good.values()), good[t],
                         results[t, 0], results[t, 1], results[t, 2]])
    return rows


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Assertions must be enabled")
    out = []
    for prime in PRIMES:
        part = run(prime)
        out.extend(part)
        print(prime, part, flush=True)
    totals = tuple(sum(row[i] for row in out) for i in (4, 5, 6))
    print("base models, lifts, split", *totals)
    assert totals == (362, 268946, 9290)
    with open("lifts.csv", "w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f)
        writer.writerow(HEADER)
        writer.writerows(out)
