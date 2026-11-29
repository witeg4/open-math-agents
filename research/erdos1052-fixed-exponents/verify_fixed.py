"""Replay a preorder certificate for a fixed 2-adic valuation. Python 3.10+."""
import argparse
import gzip
import json
from collections import Counter
from fractions import Fraction
from functools import cache
from math import isqrt, prod

def sieve(n):
    marks = bytearray([1]) * (n + 1)
    marks[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if marks[p]:
            marks[p*p::p] = bytes(1 + (n - p*p)//p)
    return tuple(i for i, mark in enumerate(marks) if mark)

PRIMES = sieve(6999)
PRIME_SET = frozenset(PRIMES)

@cache
def partial_factors(n):
    """Return proved odd prime divisors with their multiplicities."""
    found = []
    for p in PRIMES:
        if p*p > n:
            break
        if n % p == 0:
            power = 0
            while n % p == 0:
                n //= p
                power += 1
            if p != 2:
                found.append((p, power))
    if 2 < n < 7000**2:
        # Any composite in this interval had a prime divisor in the loop.
        found.append((n, 1))
    return tuple(found)

def two_order(n):
    assert n > 0
    return (n & -n).bit_length() - 1

@cache
def ratio(p, e):
    value = p**e
    return Fraction(value + 1, value)

def read_tree(a, data):
    stream = iter(data)
    stats = Counter()
    target = Fraction(2**(a+1), 2**a+1)

    def check(exact, minima, absent):
        mark = next(stream)
        assert type(mark) is int and mark >= 0
        stats['nodes'] += 1
        incoming = Counter(dict(partial_factors(2**a+1)))
        for p, e in exact.items():
            incoming.update(dict(partial_factors(p**e+1)))
        needed = {p:max(1, minima.get(p, 0), incoming[p])
                  for p in (minima.keys() | incoming.keys()) - exact.keys()}
        if mark:
            assert mark not in exact and mark not in absent and mark % 2 == 1
            assert mark in needed or mark in PRIME_SET
            if mark not in needed:
                check(exact, minima, absent | {mark})
            floor = needed.get(mark, 1)
            check(exact | {mark:floor}, minima, absent)
            check(exact | {mark:floor+1}, minima, absent)
            check(exact, minima | {mark:floor+2}, absent)
            return
        if incoming.keys() & absent or any(incoming[p] > e for p,e in exact.items()):
            stats['inconsistent valuations'] += 1
            return
        budget = a + 1 - sum(two_order(p**e+1) for p,e in exact.items())
        if len(needed) > budget:
            stats['too few factors of two'] += 1
            return
        lower = prod(ratio(p,e) for p,e in exact.items())
        if lower >= target:
            assert lower > target or needed or budget > 0
            stats['lower product bound'] += 1
            return
        if budget == 0:
            stats['budget exhausted'] += 1
            return
        # One forbidden modulus per fixed prime, and some per absent prime.
        moduli = [p**(e-incoming[p]+1) for p,e in exact.items()]
        moduli += [p for p in absent if p < 300]
        # Each representative is optional, has cost one at exponent one, and
        # dominates any omitted larger prime power in the product bound.
        reps = []
        for p in PRIMES:
            if p in exact or p in absent or p in needed or p % 4 != 1:
                continue
            if all((p+1) % m for m in moduli):
                reps.append(p)
                if len(reps) == budget:
                    break
        assert len(reps) == budget
        candidates = {p for p in PRIMES if 2 < p <= reps[-1]} | needed.keys()
        # best[b] is an upper bound with at most b factors of two available.
        # A zero denotes an impossible combination after mandatory rows.
        best = [Fraction(1)] * (budget+1)
        for p in sorted(candidates - exact.keys() - absent):
            floor = needed.get(p,1)
            choices = []
            for h in range(4):
                step = 2**h
                if h < 3 and any(pow(p,step,m) == m-1 for m in moduli):
                    continue
                e = ((floor+step-1)//step)*step
                if h < 3 and (e//step)%2 == 0:
                    e += step
                cost = two_order(p+1) if e%2 else 1
                choices.append((cost,ratio(p,e)))
            updated = [Fraction(0)]*(budget+1) if p in needed else best.copy()
            for cost, mult in choices:
                for cap in range(cost,budget+1):
                    updated[cap] = max(updated[cap],best[cap-cost]*mult)
            best = updated
        assert lower*best[-1] < target, (a,exact,minima,absent)
        stats['upper product bound'] += 1

    check({}, {}, set())
    assert next(stream, None) is None and stats['nodes'] == len(data)
    print(f'a={a}',dict(stats),flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('exponent',type=int)
    parser.add_argument('certificate')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    with gzip.open(args.certificate,'rt') as f:
        read_tree(args.exponent,json.load(f))
