"""Exclude exponents 56, 76 and 84 in the branch where 41 does not have exponent two."""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from math import prod

from exponent_36 import FIXED, PRIMES, factorization

BOUND = 10**8


def prime_powers():
    powers = []
    for p in PRIMES:
        e, value = 2, p*p
        while value <= BOUND:
            powers.append((value, p, e))
            e += 1
            value *= p
    return sorted(powers)


POWERS = prime_powers()


def verify(chosen, omitted, counts, a=56):
    counts["nodes"] += 1
    components = {**FIXED, 2: a, **chosen}
    used = Counter()
    ratio = Fraction(1, 2)
    for p, e in components.items():
        value = p**e
        used.update(factorization(value + 1))
        ratio *= Fraction(value+1, value)
    caps = {**components, 2: a+1}
    assert all(used[p] <= cap for p, cap in caps.items())
    assert ratio < 1
    mandatory = set(used) - set(components)
    assert all(p >= 41 for p in mandatory)
    slots = a+1 - used[2]
    if len(mandatory) > slots:
        counts["capacity"] += 1
        return

    gap = ratio.denominator - ratio.numerator
    lower = (ratio.numerator + gap - 1) // gap
    forbidden = [p**(cap-used[p]+1) for p, cap in caps.items()]
    known = set(components) | mandatory

    def possible(value, p, exponent):
        if value < lower or (p, exponent) in omitted:
            return False
        shift = value+1
        if any(shift % q == 0 for q in forbidden):
            return False
        twos = (shift & -shift).bit_length()-1
        other_required = len(mandatory) - int(p in mandatory)
        if twos + other_required > slots:
            return False
        if twos + other_required == slots:
            # No further distinct prime can enter the support.
            for q in known:
                while shift % q == 0:
                    shift //= q
            if shift != 1:
                return False
        return True

    best = []
    for p in sorted(mandatory):
        exponent = max(2, used[p])
        while exponent < 24 and not possible(p**exponent, p, exponent):
            exponent += 1
        best.append((p**exponent, p, exponent))

    extra = slots - len(mandatory)
    offered = set(known)
    if extra:
        start = bisect_left(POWERS, (lower,))
        for value, p, exponent in POWERS[start:]:
            if p in offered or not possible(value, p, exponent):
                continue
            best.append((value, p, exponent))
            offered.add(p)
            extra -= 1
            if extra == 0:
                break
    best.extend([(max(BOUND+1, lower), 0, 0)] * extra)
    if ratio * prod(Fraction(v+1,v) for v, _, _ in best) < 1:
        counts["product"] += 1
        return
    choices = [(v,p,e) for v,p,e in best if p and (v <= BOUND or (p in mandatory and v < 10**13))]
    assert choices
    _, p, e = min(choices)
    verify({**chosen, p: e}, omitted, counts, a)
    verify(chosen, omitted | {(p,e)}, counts, a)


if __name__ == "__main__":
    for a, (nodes, product, capacity) in {56: (2657, 1132, 197), 76: (67, 34, 0), 84: (723, 362, 0)}.items():
        counts = Counter()
        verify({59: 2, 61: 2}, {(41,2)}, counts, a)
        assert counts["nodes"] == nodes
        assert counts["product"] == product and counts["capacity"] == capacity
        assert 2 * (product+capacity) - 1 == nodes
        print(a, dict(counts))
    assert pow(2,68,17**2) == 17**2-1
    print("All a congruent to 68 modulo 136 are impossible, including when 41 has exponent two.")
