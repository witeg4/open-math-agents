"""Count the two finite core obstructions by exhaustive factorization."""
from array import array
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from math import isqrt, prod
import sys



def smallest_factors(n):
    table = array("I", range(n+1))
    for p in range(2, isqrt(n)+1):
        if table[p] == p:
            for m in range(p*p, n+1, p):
                if table[m] == m:
                    table[m] = p
    return table


def factor(n, spf):
    while n > 1:
        p = spf[n]
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        yield p, exponent


def bounds(x):
    limits = []
    power = 10
    while power < x:
        limits.append(power)
        power *= 10
    return limits+[x]


def sqrt_minus_one(p):
    g = 2
    while pow(g, (p-1)//2, p) != p-1:
        g += 1
    return pow(g, (p-1)//4, p)


def prepare(limit):
    maximum = isqrt(limit)
    spf = smallest_factors(maximum+1)
    primes = [p for p in range(3, maximum+1, 2) if spf[p] == p]
    left = {p: (p*p+1)//2 for p in primes}
    square_factors = {p: [] for p in primes}
    for q in primes:
        if q % 4 != 1:
            continue
        root = sqrt_minus_one(q)
        for residue in (root, q-root):
            for z in range(residue, maximum+1, q):
                if z not in left:
                    continue
                exponent = 0
                while left[z] % q == 0:
                    left[z] //= q
                    exponent += 1
                assert exponent
                square_factors[z].append((q, exponent))
    for z, rest in left.items():
        if rest > 1:
            square_factors[z].append((rest, 1))
        assert 2*prod(q**e for q, e in square_factors[z]) == z*z+1

    def odd_factors(n):
        while n % 2 == 0:
            n //= 2
        for p in primes:
            if p*p > n:
                break
            if n % p == 0:
                e = 0
                while n % p == 0:
                    n //= p
                    e += 1
                yield p, e
        if n > 1:
            yield n, 1

    @lru_cache(None)
    def squared_primes(n):
        original = n
        while n % 2 == 0:
            n //= 2
        out = []
        for p in primes:
            if p*p*p > n:
                break
            if n % p == 0:
                if n % (p*p) == 0:
                    out.append(p)
                while n % p == 0:
                    n //= p
        root = isqrt(n)
        if root > 1 and root*root == n:
            out.append(root)
        assert all(original % (p*p) == 0 for p in out)
        return tuple(out)

    @lru_cache(None)
    def tests(z, e):
        fs = square_factors[z] if e == 2 else list(odd_factors(z**e+1))
        direct = tuple(q for q, exponent in fs if exponent >= 2)
        shifted = tuple((q, t) for q, _ in fs for t in squared_primes(q+1))
        return direct, shifted

    return spf, tests


def count(limit):
    spf, tests = prepare(limit)
    cuts = bounds(limit)
    counts = [Counter() for _ in cuts]
    v = 1
    while v**3 <= limit:
        vf = dict(factor(v, spf))
        if all(e == 1 for e in vf.values()):
            for u in range(1, isqrt(limit//v**3)+1, 2):
                c = u*u*v**3
                exponents = {p: 3 for p in vf}
                for p, e in factor(u, spf):
                    exponents[p] = exponents.get(p, 0)+2*e
                direct = shifted = False
                for z, e in exponents.items():
                    singles, pairs = tests(z, e)
                    direct = direct or any(c % t for t in singles)
                    shifted = shifted or any(c % q and c % t for q, t in pairs)
                    if direct and shifted:
                        break
                key = "exact_square" if 2 in exponents.values() else "higher"
                bucket = counts[bisect_left(cuts, c)]
                bucket["total"] += 1
                bucket["direct"] += direct
                bucket["shifted"] += shifted
                if direct or shifted:
                    bucket["excluded"] += 1
                else:
                    bucket[key] += 1
        v += 2
    fields = ("total", "direct", "shifted", "excluded", "exact_square", "higher")
    print("limit", *fields)
    cumulative = Counter()
    for cut, group in zip(cuts, counts):
        cumulative.update(group)
        assert cumulative["total"] == sum(cumulative[k] for k in fields[-3:])
        print(cut, *(cumulative[k] for k in fields))


if __name__ == "__main__":
    count(int(sys.argv[1]))
