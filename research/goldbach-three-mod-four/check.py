"""Independently verify the first witness for every block's extremal target by trial division."""
import argparse
import csv
import math


def prime_list(limit):
    flags = bytearray(b'\x01')*(limit+1)
    flags[:2] = bytes(2)
    for p in range(2,math.isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(limit+1) if flags[p]]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('table')
    args = parser.parse_args()
    with open(args.table,newline='') as f:
        rows = list(csv.DictReader(f,delimiter='\t'))
    final = int(rows[-1]['last_k'])
    bound = max(int(r['largest_first_prime']) for r in rows)
    primes = prime_list(max(bound,math.isqrt(4*final+2)))
    choices = [p for p in primes if p <= bound and p%4 == 3]

    def prime(n):
        if n<2:
            return False
        for p in primes:
            if p*p>n:
                return True
            if n%p == 0:
                return False
        return True

    def first(k):
        return next(p for p in choices if prime(4*k+2-p))

    total = 0
    for row in rows:
        lo,hi,count,p,k = map(int,(row[key] for key in ('first_k','last_k','certified','largest_first_prime','first_k_attaining_it')))
        assert lo == (total+1 if total else 0) and lo<=k<=hi
        assert hi-lo+1-int(lo==0)==count and first(k)==p
        total += count
    assert total==final
    small = [first(k) for k in range(1,min(100_000,final)+1)]
    print('covered',total,'block extrema checked',len(rows),'individual initial witnesses checked',len(small))


if __name__ == '__main__':
    main()
