"""Verify the prime chains, initial coverage, and exact periodic densities."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import isqrt, lcm, prod
from pathlib import Path
import json
import re


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check(row):
    base, terminal, path = row["base"], row["prime"], row["chain"]
    assert base > 0 and terminal > 3 and prime(terminal)
    assert len(set(path)) == len(path)
    root = 3**base + 1
    for i, q in enumerate(path):
        assert q > 3 and prime(q)
        assert root % q == 0 or any((r+1) % q == 0 for r in path[i+1:])
    assert root * prod(q+1 for q in path) % terminal**2 == 0


def minimal(values):
    retained = []
    for n in sorted(set(values)):
        if all(n % d for d in retained):
            retained.append(n)
    return tuple(retained)


@lru_cache(None)
def prime_divisors(n):
    return tuple(p for p in range(3, n+1, 2) if n % p == 0 and prime(p))


@lru_cache(None)
def avoid(divisors):
    """Density of odd parts divisible by none of these odd divisors."""
    if not divisors:
        return Fraction(1)
    if divisors[0] == 1:
        return Fraction(0)
    relevant = Counter(p for d in divisors for p in prime_divisors(d))
    p = max(relevant, key=relevant.get)
    factors = []
    for d in divisors:
        exponent = 0
        while d % p == 0:
            exponent += 1
            d //= p
        factors.append((exponent, d))
    cap = max(e for e, _ in factors)
    value = Fraction(0)
    for j in range(cap+1):
        weight = Fraction(p-1, p**(j+1)) if j < cap else Fraction(1, p**cap)
        value += weight * avoid(minimal(d for e, d in factors if e <= j))
    return value


def groups(bases):
    grouped = defaultdict(list)
    for b in bases:
        grouped[b & -b].append(b)
    return grouped


def density(bases):
    return sum((1 - avoid(minimal(b//two_part for b in group))) / (2*two_part)
               for two_part, group in groups(bases).items())


def inclusion_exclusion(bases):
    period = lcm(*(2*b for b in bases))
    count = 0
    for group in groups(bases).values():
        coefficients = Counter()
        for b in group:
            delta = Counter({b: 1})
            for d, coefficient in coefficients.items():
                if coefficient:
                    delta[lcm(b, d)] -= coefficient
            coefficients.update(delta)
        count += sum(coefficient * (period//(2*d)) for d, coefficient in coefficients.items())
    return Fraction(count, period)


if __name__ == "__main__":
    rows = json.loads(Path(__file__).with_name("certificates.json").read_text())
    lean = Path(__file__).with_name("CoreExponentTable.lean").read_text()
    entries = re.findall(r"^  \((\d+),(\d+),(\[[\d, ]*\])\)", lean, re.MULTILINE)
    assert [(int(b), int(t), json.loads(path)) for b, t, path in entries] == [
        (row["base"], row["prime"], row["chain"]) for row in rows
    ]
    for row in rows:
        check(row)
    bases = [row["base"] for row in rows]
    sample = [row["base"] for row in rows if row["majority_subset"]]
    assert len(set(bases)) == len(bases) == 130 and len(sample) == 37
    initial = sum(any(e % (2*b) == b for b in bases) for e in range(1, 513))
    assert initial == 352
    exact = density(bases)
    smaller = inclusion_exclusion(sample)
    assert smaller == density(sample) and smaller > Fraction(1, 2)
    print(f"{len(bases)} valid chains, {initial} covered exponents from 1 through 512")
    print(f"Full density {exact} = {float(exact):.12f}")
    print(f"37-class density {smaller} = {float(smaller):.12f}")
