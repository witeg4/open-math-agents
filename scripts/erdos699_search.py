"""Exact finite checks for Erdos699.erdos_699.R1.H2.R1.H2 (witeg4).

Run with Python 3.9+:
    python3 scripts/erdos699_search.py --digits 18 --crosscheck 100000
    python3 scripts/erdos699_search.py --digits 1000 --six

If a triple fails, its binomial gcd g has all prime factors < i, and
n^i <= g*j^i with j^3 < n^2. Thus S^3 > n^i, for S the part of
binom(n,i) supported on primes < i. Also n > 3i. We enumerate every row
satisfying these two necessary conditions. A surviving row needs a j check.

Let s be the number of primes < i. For the 24 indices, 2s <= i. The two
largest prime-power components X,Y of S have (XY)^s >= S^2, hence
(XY)^3 > n^4. Every component is <= n by Kummer's carry formula.
In a dyadic interval [L,U] choose a pair of primes p,q, enumerate P=p^a
up to U, and take the smallest positive power Q of q with (PQ)^3 > L^4.
For some pair and P these powers divide the binomial whenever S^3 > n^i.

If p^a divides binom(n,i), Kummer gives at least a carry positions. An
index b >= a therefore has n mod p^b < i mod p^b. Reducing the left
residue modulo p^a gives n mod p^a < i. This leaves two short lists of
residues to intersect by CRT, even for very large n.

For six indices 3s = i+1. Since every component is <= n, each component
X has X^3 > n^(i-3(s-1)) = n^2. Here the pair 2,3 alone suffices.
"""

import argparse
from itertools import combinations
from math import comb, prod

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
INDICES = (*range(4, 27), 32)
SIX_INDICES = (5, 11, 17, 23, 26, 32)


def smooth_part(value, primes):
    rough = value
    for prime in primes:
        while rough % prime == 0:
            rough //= prime
    return value // rough


def residue_candidates(lower, upper, p_power, q_power):
    """Generate n and its two residues, each strictly below 32."""
    period = p_power * q_power
    inverse = pow(p_power, -1, q_power)
    for difference in range(-31, 32):
        first = max(0, -difference)
        last = min(p_power, q_power - difference, 32, 32 - difference) - 1
        if first > last:
            continue
        offset = p_power * ((difference * inverse) % q_power)
        start = (lower - offset - last + period - 1) // period
        for base in range(offset + start * period, upper - first + 1, period):
            for residue in range(max(first, lower - base), min(last, upper - base) + 1):
                yield base + residue, residue, residue + difference


def power_pairs(lower, upper):
    threshold = lower**4
    for p, q in combinations(PRIMES, 2):
        q_power = q
        while (p * q_power)**3 <= threshold:
            q_power *= q
        p_power = p
        while p_power <= upper:
            while q_power > q and (p_power * (q_power // q))**3 > threshold:
                q_power //= q
            if q_power <= upper:
                yield p, q, p_power, q_power
            p_power *= p


def search(limit, six):
    indices = SIX_INDICES if six else INDICES
    primes_by_index = {i: tuple(p for p in PRIMES if p < i) for i in indices}
    survivors = {i: [] for i in indices}
    two_power = three_power = 1
    for exponent in range(3, limit.bit_length()):
        lower = 1 << exponent
        upper = min(2 * lower - 1, limit)
        if six:
            while two_power**3 <= lower**2:
                two_power *= 2
            while three_power**3 <= lower**2:
                three_power *= 3
            pairs = [(2, 3, two_power, three_power)]
        else:
            pairs = power_pairs(lower, upper)
        minimum_index = {}
        for p, q, p_power, q_power in pairs:
            for n, r, s in residue_candidates(lower, upper, p_power, q_power):
                first = max(p, q, r, s) + 1
                minimum_index[n] = min(first, minimum_index.get(n, 33))
        for n, first in minimum_index.items():
            for i in indices:
                if i >= first and n > 3 * i:
                    if smooth_part(comb(n, i), primes_by_index[i])**3 > n**i:
                        survivors[i].append(n)
    return {i: sorted(rows) for i, rows in survivors.items()}


def direct_rows(limit, index):
    """Independent exhaustive scan via sliding the product of smooth parts."""
    primes = [p for p in PRIMES if p < index]
    parts = [1] + [smooth_part(n, primes) for n in range(1, limit + 1)]
    denominator = prod(parts[1:index + 1])
    numerator = denominator
    rows = []
    for n in range(index + 1, limit + 1):
        numerator = numerator // parts[n - index] * parts[n]
        if n > 3 * index and (numerator // denominator)**3 > n**index:
            rows.append(n)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--digits', type=int, default=18, help='inclusive upper bound is 10^digits')
    parser.add_argument('--six', action='store_true', help='specialized two-prime search for six indices')
    parser.add_argument('--crosscheck', type=int, default=0, help='also enumerate every row up to this bound')
    args = parser.parse_args()
    if args.digits < 1 or not 0 <= args.crosscheck <= 10**args.digits:
        parser.error('use positive digits and a crosscheck within the search bound')
    result = search(10**args.digits, args.six)
    for i, rows in result.items():
        if args.crosscheck:
            direct = direct_rows(args.crosscheck, i)
            if direct != [n for n in rows if n <= args.crosscheck]:
                raise AssertionError(f'CRT and direct enumeration disagree at index {i}')
        print(f'i={i}: {rows}')
    print(f'Checked n <= 10^{args.digits} for {len(result)} indices.')
    if args.crosscheck:
        print(f'Independent direct enumeration agrees through {args.crosscheck}.')


if __name__ == '__main__':
    main()
