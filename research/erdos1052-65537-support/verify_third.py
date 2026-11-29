"""Verify restrictions on the third prime's exponent in the 65537 profiles."""
from collections import deque
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import gzip
import json

W = 65537
K = {3, 5, 7, 19, 31, 223, 607}
OCCUPIED = {3: 5, 5: 19, 7: 223, 19: 607}
INTERVALS = {14379237889: (3310, 40421), 70657: (3472, 94465),
             341114881: (3310, 40425), 170557441: (3310, 40430)}

def primes(upper):
    sieve = bytearray(b'\1') * (upper + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(upper) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((upper-p*p)//p + 1)
    return [p for p in range(2, upper+1) if sieve[p]]

PS = primes(100000)

@lru_cache(None)
def fact(n):
    assert n <= 100000**2
    result = []
    for p in PS:
        if p*p > n:
            break
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            result.append((p, e))
    if n > 1:
        result.append((n, 1))
    return result

def survives(y, r, h):
    if h == 0 and y % 3 == 2:
        return False
    used = OCCUPIED.copy()
    work = deque((y, p, e) for p, e in fact(y**(1 << h) + 1))
    while work:
        donor, p, e = work.popleft()
        if p == W and donor == y:
            return False
        if p in (2, W, r, y):
            continue
        if p < 2100 and p not in K:
            return False
        if e > 1 or (p in used and used[p] != donor):
            return False
        if p in used:
            continue
        used[p] = donor
        if p not in K:
            work.extend((p, q, k) for q, k in fact(p+1))
    return True

def main(check_high=True):
    area = Path(__file__).resolve().parent
    data = json.loads(gzip.decompress((area/'third-exponents.json.gz').read_bytes())) if check_high else {}
    @lru_cache(None)
    def certified(q):
        if q < 20000000:
            return q >= 2 and all(q % p for p in PS if p <= isqrt(q))
        a, fs = data['primes'][str(q)]
        return (prod(p**e for p, e in fs) == q-1 and pow(a, q-1, q) == 1 and
                all(e > 0 and 1 < p < q and certified(p) and pow(a, (q-1)//p, q) != 1 for p, e in fs))
    for r, (lo, hi) in INTERVALS.items():
        ys = [y for y in PS if lo <= y <= hi and y not in (W, r)]
        odd = [y for y in ys if survives(y, r, 0)]
        assert not any(survives(y, r, 1) for y in ys)
        expected = [3967, 7933, 8191, 16381, 19423, 37633] + ([63463, 63487] if r == 70657 else [])
        assert odd == expected
        if check_high:
            for h in (2, 3):
                for y in ys:
                    rec = data['sets'][str(h)][str(y)]
                    if rec[0] == 'cases':
                        rec = rec[1][str(r)]
                    kind, arg = rec
                    if kind == 'divisor':
                        assert arg > 2 and arg % 2 and arg % 3 == 2 and pow(y, 1 << h, arg) == arg-1
                        continue
                    path = arg
                    assert path and all(certified(q) for q in path)
                    assert pow(y, 1 << h, path[0]) == path[0]-1
                    for p, q in zip(path, path[1:]):
                        assert p >= 2100 and p not in (W, r, y) and (p+1) % q == 0
                    q = path[-1]
                    if kind == 'next':
                        assert len(path) >= 2 and q < 2100 and (q in OCCUPIED or q not in K)
                    elif kind == 'forbidden':
                        assert q < 2100 and q not in K and q != 2
                    else:
                        assert kind == 'residue' and q % 3 == 2 and q not in (2, 5, W, r, y)
        print(r, 'odd-exponent possibilities', odd)
    print('All', 'four' if check_high else 'two', 'exponent classes replayed.')

if __name__ == '__main__':
    main()
