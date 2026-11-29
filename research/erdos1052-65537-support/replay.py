"""Replay the three-prime envelopes, simple-exponent obstructions, and order lifts."""
from fractions import Fraction
from math import gcd, isqrt, prod
from functools import lru_cache
from pathlib import Path
import json

W = 65537
cases = [
    (4, 4365089), (7, 14379237889), (8, 2478250459649), (9, 70657),
    (10, 341114881), (10, 170557441), (11, 730882049), (12, 4513793)
]
surviving = {7, 9, 10}
intervals = {
    14379237889: (3310, 40421), 70657: (3472, 94465),
    341114881: (3310, 40425), 170557441: (3310, 40430)
}

def prime(q):
    return q >= 2 and all(q % v for v in range(2, isqrt(q) + 1))

def factors(k):
    return Fraction(k + 1, k - 5), Fraction(k + 5, k)

def minus_one(base, h, q):
    return pow(base, 1 << h, q) == q - 1

def check():
    ps = [q for q in range(2101, 94466, 2) if prime(q)]
    first, lower = factors(W)
    assert prime(W)
    seen = set()
    total = retained = 0
    for k, r in cases:
        assert prime(r)
        if r == 170557441:
            assert 341114881 + 1 == 2 * r
        else:
            assert minus_one(W, k, r)
        a, b = factors(r)
        low = 5 + 6 / (Fraction(2101, 2097) / (first * a) - 1)
        high = 5 / (Fraction(5001, 5000) / (lower * b) - 1)
        lo = -(-low.numerator // low.denominator)
        hi = (high.numerator - 1) // high.denominator
        assert hi <= 94465
        ys = [y for y in ps if lo <= y <= hi and y not in (W, r)]
        total += len(ys)
        if k in surviving:
            assert r % 3 == 1 and intervals[r] == (lo, hi)
            seen.update(ys)
            retained += len(ys)
            h = next(i for i in range(16) if minus_one(r, i, W))
            assert not minus_one(r, h, W**2)
            assert not any(s != W and s % 3 == 2 and minus_one(r, h, s)
                           for s in range(1 + (1 << (h + 1)), 94466, 1 << (h + 1)))
        else:
            assert r % 3 == 2 and r > 94465 and not minus_one(W, k, r*r)
            assert not any(s % 3 == 2 and minus_one(W, k, s)
                           for s in range(1 + (1 << (k + 1)), 94466, 1 << (k + 1)))
    assert (total, retained, len(seen)) == (35091, 19939, 8644)
    assert all(pow(y, 4, W) != 1 and pow(y, W-1, W**2) != 1 for y in seen)
    assert pow(65536, W, W**3) == W**2-1
    assert all(prime(q) and minus_one(base, h, q) for base, roots in [
        (14379237889,[83,613,17,193]), (70657,[103,1861,41,17,577]),
        (341114881,[170557441,17,337,1889]), (170557441,[11,10168877,73,17,20129,193])
    ] for h,q in enumerate(roots))
    assert 170557441 % 11 == 10 and 10168877 % 3 == 2
    assert 20129 % 3 == 2 and not minus_one(170557441, 4, 20129**2)
    assert not minus_one(170557441, 4, W)
    pairs = json.loads(Path(__file__).with_name('binary-divisors.json').read_text())
    for l, d in pairs:
        assert prime(l) and l % 2 == 1
        x = (1 << (16*l)) + 1
        n, remainder = divmod(x, W)
        assert remainder == 0 and n % W != 0 and n % 3 == 1
        c, remainder = divmod(n, d)
        assert remainder == 0 and d % 3 == c % 3 == 2 and gcd(c, d) == 1
    archive = json.loads(Path(__file__).with_name('binary-paths.json').read_text())
    @lru_cache(None)
    def certified(q):
        if q < 20000000:
            return prime(q)
        a, fs = archive['primes'][str(q)]
        return (q > 2 and prod(p**e for p, e in fs) == q-1 and pow(a, q-1, q) == 1
                and all(1 < p < q and e > 0 and certified(p)
                        and pow(a, (q-1)//p, q) != 1 for p, e in fs))
    forbidden = {l for l, d in pairs}
    for sl, (reason, path) in archive['paths'].items():
        l = int(sl)
        assert prime(l) and l > 2 and l not in forbidden and all(certified(q) for q in path)
        assert pow(2, 16*l, path[0]) == path[0]-1
        for q, child in zip(path, path[1:]):
            assert q > 94465 and q not in intervals and (q+1) % child == 0
        last = path[-1]
        if reason == 'forbidden':
            assert last < 2100 and last not in (2,3,5,7,19,31,223,607)
        else:
            assert reason == 'spent' and len(path) >= 2 and last in (3,5,7,19)
        forbidden.add(l)
    least = next(n for n in range(3, 3000, 2) if prime(n) and n not in forbidden)
    print(f'{len(forbidden)} forbidden odd prime divisors. First unexcluded prime {least}.')
    print(f'Binary exponent at least {16*least}.')
    print(f'{total} initial supports, {retained} surviving profiles, {len(seen)} distinct third primes.')
    print('All four multiplicity bounds and all order-lift checks passed.')

if __name__ == '__main__':
    check()
