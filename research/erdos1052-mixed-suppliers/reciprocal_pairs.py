"""Enumerate reciprocal prime pairs at fixed exponent and bounded supplier multiplier."""
from math import isqrt


def prime(n):
    return n >= 2 and all(n % p for p in range(2,isqrt(n)+1))


def divisors(n):
    for p in range(2,isqrt(n)+1):
        if n % p:
            continue
        yield p
        while n % p == 0:
            n //= p
        if p*p > n:
            break
    if n > 1:
        yield n


def pairs(exponent, largest_multiplier):
    for u in range(2, largest_multiplier+1, 2):
        for p in divisors(u**exponent+1):
            assert prime(p)
            q,rem=divmod(p+1,u)
            if rem==0 and q>=5 and prime(q):
                assert p*u*q>0 and u*q==p+1 and pow(q,exponent,p)==p-1
                yield (q,p,u)


if __name__ == '__main__':
    for e in range(2,7):
        print(e,sorted(set(pairs(e,16))))
