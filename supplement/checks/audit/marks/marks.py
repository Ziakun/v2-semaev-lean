"""Independent orbit audit in the filtered finite group, p=3, e=2.

Run with Python >=3.9. No imports from other R5 checks and no dependencies.
"""
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path
import csv

P, E = 3, 2


def length(h, d):
    """Number of digits in a free coordinate of weight d below depth h."""
    return max(0, (h-d+E-1)//E)


def module(f, a, h):
    # T comes first. Drop all invisible factors.
    weights = [1]*(f-1) + [2]*f + [3]
    pairs = [(1, int(h > 1))] + [(d, length(h, d)) for d in weights]
    return tuple((d, n, min(a, n)) for d, n in pairs if n)


def elementary_moves(data):
    # Sender i -> receiver j. The powers n_i and n_j are those of U_h
    # BEFORE reduction modulo 3^a. Test order and depth separately.
    sizes = [P**b for d, n, b in data]
    stride = [prod(sizes[:i]) for i in range(len(data))]
    moves = []
    for i, (d_i, n_i, b_i) in enumerate(data):
        for j, (d_j, n_j, b_j) in enumerate(data):
            if i == j:
                # x_i += x_i; 2 generates the units modulo 3^b.
                shift = 1
                if {pow(2, r, sizes[i]) for r in range(sizes[i])} != {
                    u for u in range(sizes[i]) if u % P
                }:
                    raise ArithmeticError('diagonal generator')
            else:
                allowed = [r for r in range(b_j)
                           if n_i+r >= n_j and d_j+E*r >= d_i]
                if not allowed:
                    continue
                # All other coefficients arise by iteration.
                shift = P**min(allowed)
            m = sizes[j]
            steps = [[(((y+shift*x) % m)-y)*stride[j] for y in range(m)]
                     for x in range(sizes[i])]
            moves.append((i, j, steps))
    return sizes, moves


def end_signature(k, data):
    """Image set of x under the entire filtered endomorphism ring of U_h.

    Return the exponents defining its coordinate ideals in U_h / 3^a U_h.
    Compute the constraints again, directly from the truncated coordinates.
    """
    signature = []
    for d_j, n_j, b_j in data:
        lowest = b_j
        for i, (d_i, n_i, b_i) in enumerate(data):
            # Scan possible images of the generator of the i-th factor.
            for r in range(n_j):
                if P**n_i * P**r % P**n_j:
                    continue
                # Every nonzero digit of the sender must preserve depth.
                if any(d_j+E*(r+s) < d_i+E*s
                       for s in range(n_i) if r+s < n_j):
                    continue
                lowest = min(lowest, k[i]+r)
        signature.append(lowest)
    return tuple(signature)


def invariant_counts(data):
    """Enumerate valuation patterns and count all their elements exactly."""
    by_sig, lookup = Counter(), {}
    for k in product(*(range(b+1) for d, n, b in data)):
        size = prod(1 if r == b else (P-1)*P**(b-1-r)
                    for r, (d, n, b) in zip(k, data))
        label = end_signature(k, data)
        lookup[k] = label
        by_sig[label] += size
    return by_sig, lookup


def digits(index, sizes):
    xs = []
    for m in sizes:
        index, x = divmod(index, m)
        xs.append(x)
    return xs


def valuation(x, b):
    if not x:
        return b
    k = 0
    while x % P == 0:
        k += 1
        x //= P
    return k


def components(data):
    sizes, moves = elementary_moves(data)
    total = prod(sizes)
    counts, lookup = invariant_counts(data)
    if sum(counts.values()) != total:
        raise ArithmeticError('invariant counts')
    seen = bytearray(total)
    components = []
    for seed in range(total):
        if seen[seed]:
            continue
        seed_digits = digits(seed, sizes)
        seed_pattern = tuple(valuation(x, b)
                             for x, (_, _, b) in zip(seed_digits, data))
        label = lookup[seed_pattern]
        seen[seed] = 1
        stack = [seed]
        size = 0
        while stack:
            u = stack.pop()
            xs = digits(u, sizes)
            size += 1
            for i, j, steps in moves:
                v = u + steps[xs[i]][xs[j]]
                if not seen[v]:
                    seen[v] = 1
                    stack.append(v)
        # Entire orbit of the full automorphism group lies in this level
        # set, and the component from generators already fills it.
        if counts.pop(label, None) != size:
            raise ArithmeticError(('component versus endomorphisms', data,
                                    label, size))
        components.append((seed_digits, label, size))
    if counts or sum(seen) != total:
        raise ArithmeticError('missing elements')
    return total, len(moves), components


def predicted(f, a, h):
    # Independent comparison with the proposed closed orbit count.
    free_weights = (1, 2, 3) if f > 1 else (2, 3)
    def A(l):
        return 1 + sum(E*k+d < l for k in range(a) for d in free_weights)
    return h if h <= P else A(h)+A(h-E)-int(f > 1)


def size_formula(f, a, h, data, xs):
    """Closed cardinality of the orbit of a given seed, as in README_RU."""
    if h <= P:
        if not any(xs):
            return 'zero', 1
        d = min(c[0] for x, c in zip(xs, data) if x)
        return f'd={d}', (P**f-1)*P**(f*(h-1-d))

    # Indices here are in increasing lexicographic order (digit, weight).
    free = Counter((k, d) for d, n, b in data[1:] for k in range(b))
    support = [(valuation(x, b), d)
               for x, (d, n, b) in zip(xs[1:], data[1:]) if x]
    has_t = xs[0] != 0 and (0, 1) not in support
    l = h-E if has_t else h
    active = {s: m for s, m in free.items() if E*s[0]+s[1] < l}
    pivot = min((s for s in support if s in active), default=None)
    size = 1
    if pivot is not None:
        size = (P**active[pivot]-1) * P**sum(
            m for s, m in active.items() if s > pivot)
    if has_t:
        size *= (P-1)*P**(sum(free.values())-sum(active.values()))
    elif pivot == (0, 1):
        size *= P
    suffix = 'zero' if pivot is None else f'{pivot[0]}:{pivot[1]}'
    return ('T/' if has_t else 'F/')+suffix, size


def vector(xs):
    return ' '.join(map(str, xs)) or '-'


def main():
    totals = Counter()
    path = Path(__file__).with_name('orbits.csv')
    with path.open('w', newline='', encoding='utf-8') as stream:
        rows = csv.writer(stream, lineterminator='\n')
        rows.writerow(('p', 'e', 'f', 'a', 'h', 'weights', 'exponents_Uh',
                       'exponents_quotient', 'seed', 'End_ideal', 'normal_form', 'orbit_size'))
        print('p=3 e=2 | h=1,...,8 | graph=End=prediction (checked per level)')
        for f, a in product((1, 2), (1, 2, 3)):
            values = []
            for h in range(1, 9):
                data = module(f, a, h)
                total, nmoves, orbits = components(data)
                expected = predicted(f, a, h)
                if len(orbits) != expected:
                    raise ArithmeticError((f, a, h, len(orbits), expected))
                if sum(n for _, n, _ in data) != f*(h-1):
                    raise ArithmeticError('wrong size of U_h')
                values.append(len(orbits))
                totals.update(tests=1, vertices=total, edges=total*nmoves,
                              orbits=len(orbits))
                cols = [vector(c) for c in zip(*data)] if data else ['-']*3
                forms = set()
                for seed, label, count in orbits:
                    form, exact = size_formula(f, a, h, data, seed)
                    if form in forms or count != exact:
                        raise ArithmeticError(('size formula', f, a, h,
                                               seed, form, count, exact))
                    forms.add(form)
                    rows.writerow((P, E, f, a, h, *cols, vector(seed),
                                   vector(label), form, count))
            print(f'f={f} a={a} |', *values)
    print('Totals:', *[f'{key}={n}' for key, n in totals.items()])
    print('All normal forms distinct per case. All orbit cardinalities agree.')
    print('OK')


if __name__ == '__main__':
    main()
