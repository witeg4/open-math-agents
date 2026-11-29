"""Exclude v_2(n) = 24, 28, 32 by enumerating at most 128 square patterns."""
from fractions import Fraction
from math import isqrt, prod

from check import SIMPLE

SCALE = 10**14
CUTOFF = 599


def prime_divisors(value):
    divisors = set()
    trial = 2
    while trial*trial <= value:
        if value % trial == 0:
            divisors.add(trial)
            while value % trial == 0:
                value //= trial
        trial = 3 if trial == 2 else trial+2
    if value > 1:
        divisors.add(value)
    return divisors


SMALL_PRIMES = [p for p in range(41, CUTOFF+1)
                if all(p % d for d in range(2, isqrt(p)+1))]


def exclusion_counts(a, tested):
    components = a-21
    mandatory = {61, 421} | {q for q in prime_divisors(2**a+1) if q >= 41}
    fixed = (Fraction(244, 243) * prod(1+Fraction(1, p) for p in SIMPLE)
             * (1+Fraction(1, 29**2)) * (1+Fraction(1, 2**a)) / 2)
    children = {p: {q for q in prime_divisors(1+p*p) if q >= 41} for p in tested}
    counts = [0, 0, 0]
    for mask in range(1 << len(tested)):
        squares = {p for bit, p in enumerate(tested) if mask & (1 << bit)}
        required = mandatory | squares
        for p in squares:
            required |= children[p]
        if len(required) > components:
            counts[0] += 1
            continue
        ratio = fixed * prod(1+Fraction(1, p*p) for p in squares)
        if ratio > 1:
            counts[1] += 1
            continue

        def rounded(p):
            exponent = 3 if p in tested or p % 5 not in (1, 4) else 2
            return SCALE//p**exponent + 1

        known_units = sum(rounded(p) for p in required-squares)
        slots = components-len(required)
        weights = [rounded(p) for p in SMALL_PRIMES if p not in required]
        # Each further prime above CUTOFF fits in one otherwise unused slot.
        weights.extend([SCALE//(CUTOFF+1)**2+1] * slots)
        best = known_units + sum(sorted(weights, reverse=True)[:slots])
        assert Fraction(best, SCALE) < 1-ratio, (a, squares)
        counts[2] += 1
    assert sum(counts) == 1 << len(tested)
    return counts


if __name__ == "__main__":
    for a, tested, expected in [
        (24, (41, 59, 61), [8, 0, 0]),
        (28, (41, 59, 61), [0, 0, 8]),
        (32, (41, 59, 61, 71, 79, 89, 101), [34, 0, 94]),
    ]:
        result = exclusion_counts(a, tested)
        assert result == expected
        print(a, result, "all patterns excluded")
