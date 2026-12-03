"""Verify the finite part of the small square-class result with integer arithmetic."""
from bisect import bisect_right
from math import isqrt


START = 1_000_000
ANALYTIC = 8_000_000_000
MAX_ODD = 1249


def primes_through(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p) // p + 1)
    return [p for p, flag in enumerate(sieve) if flag]


def is_prime(value, primes):
    for p in primes:
        if p*p > value:
            return True
        if value % p == 0:
            return value == p
    raise ArithmeticError("trial divisor table exhausted")


def check_small(n, primes):
    first = n <= 6
    second = n <= 5 or isqrt(2*n)**2 == 2*n
    index = bisect_right(primes, n)
    while not (first and second):
        p = primes[index]
        if p >= 2*n:
            raise ArithmeticError(f"missing witness at {n}")
        first |= pow(-n, (p-1)//2, p) == p-1
        second |= pow(2*n, (p-1)//2, p) == 1
        index += 1


def progression_cover(u, primes):
    modulus = 8*u
    left = START
    count = 0
    while left < ANALYTIC:
        # p = -1 mod modulus, strictly below 2*left.
        p = (2*left // modulus) * modulus - 1
        while p > left and not is_prime(p, primes):
            p -= modulus
        if p <= left:
            raise ArithmeticError(f"no covering prime for u={u}, n={left}")
        # The same prime covers every integer n in [left, p).
        left = p
        count += 1
    return count


def main():
    primes = primes_through(2*START)
    small = set()
    count = 0
    kernels = 0
    for u in range(1, MAX_ODD+1, 2):
        if any(u % (p*p) == 0 for p in primes[:bisect_right(primes, isqrt(u))]):
            continue
        kernels += 1
        for d in (u, 2*u):
            small.update(d*s*s for s in range(1, isqrt((START-1)//d)+1) if d*s*s >= 6)
        count += progression_cover(u, primes)
    for n in sorted(small):
        check_small(n, primes)
    print(f"{kernels} odd squarefree kernels, {2*kernels} square classes, "
          f"{len(small)} small inputs, {count} prime intervals verified")


if __name__ == "__main__":
    main()
