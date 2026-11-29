"""Exact abundance bounds for the prescribed nine simple odd prime factors."""
from fractions import Fraction
from math import gcd, isqrt, prod

SIMPLE = (5, 7, 11, 13, 17, 19, 23, 31, 37)
WHEEL = prod((2, 3, 5, 7, 11, 13, 17, 19, 23, 29))
SCALE = 10**12
CUTOFF = 30000


def upper_without_squares(omitted):
    # A prime >= 41 is coprime to every factor of WHEEL. Composite
    # candidates only enlarge the upper bound. Each term is rounded upward.
    units = 0
    for p in range(41, CUTOFF):
        if gcd(p, WHEEL) != 1:
            continue
        exponent = 2 if p % 5 in (1, 4) and p not in omitted else 3
        units += SCALE // (p**exponent) + 1
    small = Fraction(1, 29**(3 if 29 in omitted else 2))
    # For odd p > B, sum 1/p^2 <= 1/(2B), since successive odd
    # integers differ by at least two. Here B = 29999.
    tail = Fraction(1, 2*(CUTOFF-1))
    return units, small + Fraction(units, SCALE) + tail


if __name__ == "__main__":
    known = Fraction(244, 243) * prod(Fraction(p+1, p) for p in SIMPLE)
    needed = 1 - known * (1+Fraction(1, 2**24))/2
    assert known == Fraction(127926272, 64132211)
    for omitted, expected in [((29,), 2555259041), ((41, 59, 61), 1428140378)]:
        units, upper = upper_without_squares(omitted)
        assert units == expected and upper < needed
        print(f"Excluding squares at {omitted} gives upper bound {upper} < {needed}.")
    for p, q in [(29, 421), (59, 1741), (61, 1861)]:
        assert p*p + 1 == 2*q
        assert all(q%d for d in range(2, isqrt(q)+1))
    assert 41**2+1 == 2*29**2
