"""Certify the assigned minor-arc bound by integer arithmetic and enclosed roots of unity."""
import argparse
import math
from fractions import Fraction

import numpy as np
from flint import arb, ctx

TABLE = 1 << 16
SCALE = 1 << 20
ERROR = 7 * SCALE // TABLE + 1
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19)


def cosine_table():
    ctx.prec = 100
    table = np.empty(TABLE, dtype=np.int64)
    for t in range(TABLE):
        c = ((arb(2*t)/TABLE).cos_pi() * SCALE).floor().unique_fmpz()
        if c is None:
            raise ArithmeticError(f'ambiguous rounded cosine at {t}')
        table[t] = int(c)
    return table


def prime_sets(last):
    prime = np.ones(12*last+6, dtype=bool)
    prime[:2] = False
    for p in range(2, math.isqrt(len(prime)-1)+1):
        if prime[p]:
            prime[p*p::p] = False
    x = np.arange(1, last, dtype=np.int64)
    return x[prime[6*x-1] & prime[12*x-1]], x[prime[6*x-1] & prime[6*x+5]]


def singular_factor(n):
    sigma = Fraction(1)
    for p in SMALL_PRIMES:
        count = sum(all(v % p for v in (6*x-1, 12*x-1, 6*(n-x)-1, 6*(n-x)+5))
                    for x in range(p))
        sigma *= Fraction(count*p**3, (p-1)**4)
    return sigma


def major_indices(n):
    k = n.bit_length()-1
    major = set()
    for q in range(1, k+1):
        for a in range(q+1):
            lo = max(0, (a*n-k+q-1)//q)
            hi = min(n-1, (a*n+k)//q)
            major.update(range(lo, hi+1))
    return major


def certify(n, all_a, all_b, cosine):
    a = all_a[:all_a.searchsorted(n)]
    b = all_b[:all_b.searchsorted(n)]
    hits = np.intersect1d(a, n-b, assume_unique=True).size
    major = major_indices(n)
    assert all((-r) % n in major for r in major)
    # Look up the approximate real and imaginary components of exp(2*pi*i*j/n).
    phase = np.arange(n, dtype=np.int64)*TABLE//n
    re = cosine[phase]
    im = cosine[(phase-TABLE//4) % TABLE]
    ea, eb = ERROR*len(a), ERROR*len(b)
    center, radius = 0, 0
    for r in sorted(major):
        if 2*r > n:
            continue
        ia, ib = (r*a) % n, (r*b) % n
        ar, ai = int(re[ia].sum()), int(im[ia].sum())
        br, bi = int(re[ib].sum()), int(im[ib].sum())
        err = ea*(abs(br)+abs(bi)) + eb*(abs(ar)+abs(ai)) + 2*ea*eb
        weight = 1 if r == 0 or 2*r == n else 2
        center += weight*(ar*br-ai*bi)
        radius += weight*err
    minor_lower = n*int(hits)-Fraction(center+radius, SCALE**2)
    major_lower = Fraction(center-radius, SCALE**2)
    log_floor = (arb(12*n).log()*SCALE).floor().unique_fmpz()
    if log_floor is None:
        raise ArithmeticError(f'ambiguous rounded logarithm at {n}')
    scaled = singular_factor(n)*n*n*SCALE**4
    w_lower = scaled/(int(log_floor)+1)**4
    w_upper = scaled/int(log_floor)**4
    assert w_lower > 0
    if 3*minor_lower < -2*w_lower or 4*major_lower < 3*w_upper:
        raise ArithmeticError(f'inconclusive error bound at {n}')
    # Each ratio bounds the corresponding true mass divided by W from below.
    minor_denom = w_lower if minor_lower < 0 else w_upper
    return n, hits, len(major), (1000*minor_lower)//minor_denom, (1000*major_lower)//w_upper


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('indices', type=int, nargs='+')
    parser.add_argument('--samples', action='store_true', help='check the listed individual indices')
    args = parser.parse_args()
    if args.samples:
        indices = sorted(set(args.indices))
    elif len(args.indices) == 2 and args.indices[0] <= args.indices[1]:
        indices = range(args.indices[0], args.indices[1]+1)
    else:
        parser.error('give an inclusive first and last index, or use --samples')
    last = indices[-1]
    if indices[0] < 262144 or last > 2**23:
        parser.error('supported indices are in [262144, 8388608]')
    assert last*last < 2**63 and last*SCALE < 2**63
    table = cosine_table()
    a,b = prime_sets(last)
    print('n\tpairs\tmajor_count\tminor_lower_per_thousand_W\tmajor_lower_per_thousand_W', flush=True)
    for n in indices:
        print(*certify(n,a,b,table), sep='\t', flush=True)


if __name__ == '__main__':
    main()
