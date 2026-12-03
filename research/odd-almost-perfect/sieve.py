"""Upper bound the abundancy of odd numbers whose exponents are all 2 modulo 3."""
import argparse
from math import isqrt

from periodic import extrapolate, make_wheel


def primes_mask(limit):
    prime = bytearray(b'\x01') * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p)//p + 1)
    return prime


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=100_000_000)
    parser.add_argument('--trial', type=int, default=5000)
    args = parser.parse_args()
    limit = args.limit
    assert 5 <= args.trial <= limit
    trial = primes_mask(args.trial)
    eligible = primes_mask(limit)
    # Every divisor of sigma(n)=2*s^2-1 is 1 or 7 modulo 8, including p²+p+1.
    for r in (1, 3):
        eligible[r::8] = bytes((limit-r)//8 + 1)
    eligible[2] = 0
    for q in range(3, args.trial + 1):
        if not trial[q] or q%8 not in (3, 5):
            continue
        for r in range(q):
            if (r*r+r+1)%q == 0:
                eligible[r::q] = bytes((limit-r)//q + 1)
    scale = 10**16
    upper = scale
    count = 0
    first = []
    p = eligible.find(1)
    while p >= 0:
        if len(first) < 12:
            first.append(p)
        upper = (upper*p + p-2)//(p-1)
        count += 1
        p = eligible.find(1, p+1)
    # At most r primes above L multiply the product by at most 1/(1-r/L),
    # from (1-1/L)^r >= 1-r/L. Use 1/n <= 1/100 for five distinct odd primes.
    r = limit - (100*upper*limit + 199*scale-1)//(199*scale)
    assert 0 < r < limit
    assert 100*upper*limit <= 199*scale*(limit-r)
    print('cutoff',limit,'trial',args.trial,'surviving primes',count,'first',first)
    print('product upper bound',upper,'/',scale,'maximum excluded factor count',r)
    wheel = make_wheel()
    for label, top, bottom in [('uniform', 1, 1), ('one exception', 7, 6),
                               ('two exceptions, 3 and 7 absent', 143, 120)]:
        print(label)
        extrapolate(limit, (upper*top + bottom-1)//bottom, scale, wheel)


if __name__ == '__main__':
    main()
