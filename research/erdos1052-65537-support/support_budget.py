"""Verify the finite witnesses used in the support-size argument."""
from fractions import Fraction
from functools import lru_cache
from math import ceil, isqrt
from pathlib import Path
import json

from replay import W, cases, check

DIRECTORY = Path(__file__).resolve().parent
NAMED = {r for _, r in cases}
SMALL = {2, 3, 5, 7, 19, 31, 223, 607}
OCCUPIED = {3: 5, 5: 19, 7: 223, 19: 607}


def verify_weights():
    pairs = json.loads((DIRECTORY / "binary-divisors.json").read_text())
    paths = json.loads((DIRECTORY / "binary-paths.json").read_text())["paths"]
    assert len({l for l, _ in pairs}) == len(pairs) == 143
    for l, _ in pairs:
        assert all(pow(65536, l, r) != r - 1 for r in NAMED)
    vertices = set()
    singles = 0
    for exponent, (_, path) in paths.items():
        if len(path) == 1:
            assert (int(exponent), path[0]) == (3, 193)
            continue
        singles += 1
        for p in path[:-1]:
            assert p % 3 == 1 and p != W and p not in NAMED and p not in vertices
            vertices.add(p)
    assert singles == 72 and len(vertices) == 77
    print("143 two-prime and 72 one-prime conditions verified. Their weighted sum is at most 42.")


def support_floor(count, named):
    remaining = Fraction(2101, 2097)
    for q in (W, named):
        remaining *= Fraction(q - count - 2, q + 1)
    assert remaining > 1
    return ceil(((count + 2) * remaining + 1) / (remaining - 1))


def smallest_other_upper(count, named):
    fixed = Fraction(W + 5, W) * Fraction(named + 5, named)

    def insufficient(cutoff):
        return fixed * Fraction(cutoff + 5, cutoff) ** (count - 2) <= Fraction(5001, 5000)

    low, high = 1, 2
    while not insufficient(high):
        high *= 2
    while low < high:
        middle = (low + high) // 2
        if insufficient(middle):
            high = middle
        else:
            low = middle + 1
    return low - 1


@lru_cache(None)
def primes_of(n):
    factors = []
    for p in range(2, isqrt(n) + 1):
        if p * p > n:
            break
        if n % p:
            continue
        factors.append(p)
        while n % p == 0:
            n //= p
    if n > 1:
        factors.append(n)
    return factors


@lru_cache(None)
def contradiction_path(q):
    if q < 2100 and q not in SMALL:
        return (q,)
    for child in primes_of(q + 1):
        if child == 2:
            continue
        if child in OCCUPIED and OCCUPIED[child] != q:
            return q, child
        if child not in SMALL:
            path = contradiction_path(child)
            if path:
                return (q,) + path
    return ()


def primitive_period(q):
    order = q - 1
    for p in primes_of(order):
        while order % p == 0 and pow(2, order // p, q) == 1:
            order //= p
    if order % 64 == 32:
        return order // 32
    return None


def minimal(periods):
    result = []
    for d in sorted(set(periods)):
        if all(d % earlier for earlier in result):
            result.append(d)
    return result


def verify_floors():
    maximum = max(support_floor(m, r) for m in range(3, 45) for r in NAMED)
    roots = []
    for q in range(33, maximum, 32):
        if q == W or primes_of(q) != [q]:
            continue
        period = primitive_period(q)
        if period and (path := contradiction_path(q)):
            assert period % 2 == 1 and pow(65536, period, q) == q - 1
            roots.append((q, period, path))
    for m in range(3, 45):
        families = []
        for r in NAMED:
            bound = support_floor(m, r)
            periods = []
            for q, period, path in roots:
                if q >= bound or q == r:
                    continue
                assert all(p < bound and p not in (W, r) for p in path[:-1])
                assert all((p + 1) % s == 0 for p, s in zip(path, path[1:]))
                last = path[-1]
                assert (last < 2100 and last not in SMALL) or (
                    len(path) >= 2 and last in OCCUPIED and OCCUPIED[last] != path[-2]
                )
                periods.append(period)
            families.append(minimal(periods))
        common = minimal(d for d in set().union(*map(set, families))
                         if all(any(d % b == 0 for b in family) for family in families))
        if m in (3, 4, 8, 16, 24, 32, 40, 44):
            print(f"{m} repeated primes: excluded divisors {common}")
        assert {3, 7, 43} <= set(common)
        if m == 44:
            assert len(common) == 16
    assert support_floor(44, 70657) == 89911
    bounds = [smallest_other_upper(m, r) for m in range(3, 45) for r in NAMED]
    assert max(bounds) == smallest_other_upper(44, 70657) == 3967633
    print("Every support contains another repeated prime at most 3967633 besides W and its named prime.")


if __name__ == "__main__":
    check()
    verify_weights()
    verify_floors()
