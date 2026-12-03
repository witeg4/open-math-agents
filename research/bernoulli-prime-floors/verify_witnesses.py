"""Recompute the Euler–Jacobi certificates for Bernoulli floors without explicit divisors."""
import argparse
import csv
import hashlib
from concurrent.futures import ProcessPoolExecutor

import gmpy2

from screen import floor_at


def verify(row):
    n = floor_at(int(row['index']))
    a = int(row['base'])
    if n < 3 or n % 2 == 0 or gmpy2.gcd(n, a) != 1:
        raise ValueError(f"invalid Euler–Jacobi input at {row['index']}")
    residue = gmpy2.powmod(a, (n-1)//2, n)
    symbol = int(gmpy2.jacobi(a, n))
    if residue == symbol % n:
        raise ArithmeticError(f"no compositeness witness at {row['index']}")
    raw = int(residue).to_bytes((residue.bit_length()+7)//8, 'big')
    if hashlib.sha256(raw).hexdigest() != row['residue_sha256']:
        raise ArithmeticError(f"residue digest mismatch at {row['index']}")
    return row['index']


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('table')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--indices', type=int, nargs='+')
    args = parser.parse_args()
    with open(args.table, newline='') as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    if args.indices:
        selected = set(args.indices)
        rows = [r for r in rows if int(r['index']) in selected]
        if {int(r['index']) for r in rows} != selected:
            parser.error('requested index missing from table')
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for i in pool.map(verify, rows):
            print(i, 'composite', flush=True)


if __name__ == '__main__':
    main()
