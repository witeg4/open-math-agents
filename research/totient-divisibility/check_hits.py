"""Cross-check each reported hit by trial division and prime-factor formulas."""
import sys
from math import isqrt, prod


def primes_up_to(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = b'\x00' * ((n-p*p)//p + 1)
    return [p for p, flag in enumerate(sieve) if flag]


def factors(n, primes):
    result = []
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            result.append((p, e))
    if n > 1:
        result.append((n, 1))
    return result


def sigma(f):
    return prod((p**(e+1)-1)//(p-1) for p, e in f)


def phi(f):
    return prod((p-1)*p**(e-1) for p, e in f)


def check(lines):
    last, matches, exceptions = lines[-1].strip().split(', ')
    bound = int(last.split()[1])
    hits = [int(s.split()[1]) for s in lines[:-1] if s.startswith('match ')]
    assert len(hits) == int(matches.split()[1]) and exceptions == 'counterexamples 0'
    assert hits == sorted(set(hits))
    primes = primes_up_to(isqrt(2*bound+1))
    for n in hits:
        assert 6 <= n <= bound and n % 2 == 0
        minus, plus = factors(2*n-1, primes), factors(2*n+1, primes)
        assert minus == [(2*n-1, 1)]
        assert (sigma(minus)*sigma(plus)) % (2*n*phi(factors(n, primes))) == 0
    print(f'Independently checked {len(hits)} reported hits through {bound}.')


if __name__ == '__main__':
    check(sys.stdin.readlines())
