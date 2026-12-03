"""Verify primitive divisors in consecutive four-live-row Life generations."""
import argparse
from math import gcd


def generations(count):
    values = []
    a = 15
    for _ in range(count):
        values.append(a)
        b, c = a << 1, a << 2
        a = (a ^ b ^ c) - (a & b & c)
    return values


def remainder_tree(values):
    """For every index i return the product of earlier entries, reduced mod a_i."""
    levels = [values]
    while len(levels[-1]) > 1:
        row = levels[-1]
        levels.append([row[i] * row[i+1] if i+1 < len(row) else row[i]
                       for i in range(0, len(row), 2)])
    residues = [1]
    for row in reversed(levels[:-1]):
        children = []
        for j, prev in enumerate(residues):
            left = row[2*j]
            children.append(prev % left)
            if 2*j+1 < len(row):
                right = row[2*j+1]
                children.append((prev % right) * (left % right) % right)
        residues = children
    return residues


def successive_bits(count):
    """Independent coordinate simulation with the eight-neighbour Life counts."""
    rows = {0, 1, 2, 3}
    for t in range(count):
        yield sum(1 << (i+t) for i in rows)
        next_rows = set()
        for i in range(-t-1, 5+t):
            neighbors = 3*(i-1 in rows) + 2*(i in rows) + 3*(i+1 in rows)
            if neighbors == 3 or (i in rows and neighbors == 2):
                next_rows.add(i)
        rows = next_rows


def verify(count, use_gmp):
    values = generations(count)
    count_to_compare = min(count, 128)
    if list(successive_bits(count_to_compare)) != values[:count_to_compare]:
        raise ArithmeticError('independent Life simulation mismatch')
    GCD = gcd
    if use_gmp:
        from gmpy2 import mpz, gcd as GCD
        values = list(map(mpz, values))
    residues = remainder_tree(values)
    partial = 1
    for i, (n, residue) in enumerate(zip(values, residues)):
        if i < 128:
            if residue != partial % n:
                raise ArithmeticError('prefix residue mismatch')
            partial *= n
        remainder = n
        while True:
            common = GCD(remainder, residue)
            if common == 1:
                break
            remainder //= common
        if remainder == 1:
            raise ArithmeticError(f'generation {i} has no new prime divisor')
        if n % remainder or GCD(remainder, residue) != 1:
            raise ArithmeticError(f'invalid coprime divisor at {i}')
    print(f'Every generation 0 through {count-1} has a primitive prime divisor.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('count', type=int)
    parser.add_argument('--gmp', action='store_true', help='use GMP for large products')
    args = parser.parse_args()
    if args.count < 1:
        parser.error('count must be positive')
    verify(args.count, args.gmp)
