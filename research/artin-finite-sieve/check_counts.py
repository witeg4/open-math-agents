"""Cross-check the power tests with a separate multiplicative-order calculation."""
from fractions import Fraction
from math import isqrt, prod


def smallest_factors(limit):
    factors = list(range(limit))
    for p in range(2, isqrt(limit - 1) + 1):
        if factors[p] == p:
            for n in range(p * p, limit, p):
                if factors[n] == n:
                    factors[n] = p
    return factors


def index_of_two(p, factors):
    order = p - 1
    rest = order
    while rest > 1:
        q = factors[rest]
        while rest % q == 0:
            rest //= q
        while order % q == 0 and pow(2, order // q, p) == 1:
            order //= q
    return (p - 1) // order


def main():
    limit = 1_000_000
    factors = smallest_factors(limit)
    cutoffs = (2, 3, 5, 7, 11, 13, 17, 19)
    counts = [0] * len(cutoffs)
    for p in range(3, limit, 2):
        if factors[p] != p or p % 8 == 1:
            continue
        index = index_of_two(p, factors)
        counts[0] += 1
        passed = True
        for i, q in enumerate(cutoffs[1:], start=1):
            failed = (p - 1) % q == 0 and pow(2, (p - 1) // q, p) == 1
            if failed != (index % q == 0):
                raise ArithmeticError(f'inconsistent divisibility at {p=}, {q=}')
            passed = passed and not failed
            counts[i] += passed
    for i, b in enumerate(cutoffs):
        density = Fraction(3, 4) * prod(1 - Fraction(1, q * (q - 1)) for q in cutoffs[1:i+1])
        print(b, counts[i], density)


if __name__ == '__main__':
    main()
