"""A finite product certificate excluding v_2(n) = 36."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod

from check import SIMPLE
from small_exponents import prime_divisors

A = 36
BOUND = 10**8
FIXED = {2: A, 3: 5, 29: 2, **{p: 1 for p in SIMPLE}}
PRIMES = [p for p in range(41, isqrt(BOUND)+1)
          if all(p % d for d in range(2, isqrt(p)+1))]


@lru_cache(None)
def factorization(value):
    powers = Counter()
    for q in prime_divisors(value):
        while value % q == 0:
            powers[q] += 1
            value //= q
    assert value == 1
    return powers


def verify(chosen, excluded, counts, a=A, bound=BOUND, primes=PRIMES):
    counts["nodes"] += 1
    components = {**FIXED, 2: a, **chosen}
    ratio = Fraction(1, 2)
    used = Counter()
    for p, exponent in components.items():
        v = p**exponent
        ratio *= Fraction(v+1, v)
        used.update(factorization(v+1))

    # Every selected shifted factor divides the product 2n.
    capacities = {**components, 2: a+1}
    assert all(used[p] <= cap for p, cap in capacities.items())
    required = {p for p in used if p >= 41 and p not in chosen}
    remaining = a+1-used[2]
    if len(required) > remaining:
        counts["capacity"] += 1
        return
    assert ratio < 1
    forbidden_powers = [p**(cap-used[p]+1) for p, cap in capacities.items()]

    def smallest_power(p):
        exponent = max(2, used[p])
        value = p**exponent
        while exponent < 20:
            allowed = ((p, exponent) not in excluded
                       and ratio.numerator <= (ratio.denominator-ratio.numerator)*value
                       and all((value+1) % divisor for divisor in forbidden_powers))
            if allowed:
                break
            exponent += 1
            value *= p
        # Beyond the tested range, allow the current power unconditionally.
        return value, p, exponent

    compulsory = [smallest_power(p) for p in required]
    free = remaining-len(required)
    optional = [(bound+1, 0, 0)]*free
    if free:
        optional.extend(smallest_power(p) for p in primes
                        if p not in required and p not in chosen)
    best = compulsory + sorted(optional)[:free]
    maximum = ratio * prod(Fraction(v+1, v) for v, _, _ in best)
    if maximum < 1:
        counts["product"] += 1
        return

    choices = [(v, p, e) for v, p, e in best if p and v <= bound]
    assert choices, (chosen, excluded)
    _, p, e = min(choices)
    verify({**chosen, p: e}, excluded, counts, a, bound, primes)
    verify(chosen, excluded | {(p, e)}, counts, a, bound, primes)


if __name__ == "__main__":
    counts = Counter()
    verify({}, set(), counts)
    assert counts == {"nodes": 201, "capacity": 27, "product": 74}
    print(dict(counts), "all 101 leaves closed")
