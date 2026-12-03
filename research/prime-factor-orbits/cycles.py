"""Enumerate simple cycles of a bounded length in the 2p-1 factor graph."""
import argparse
from functools import lru_cache
from math import isqrt


def primes_through(n):
    flags = bytearray([1]) * (n + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((n - p*p)//p + 1)
    return [p for p, flag in enumerate(flags) if flag]


def enumerate_cycles(length):
    bound = length * 2**(length-1)
    primes = primes_through(max(bound, isqrt(2**length * bound) + 1))

    @lru_cache(maxsize=250000)
    def neighbors(p):
        rest = 2*p-1
        factors = []
        for f in primes:
            if f*f > rest:
                break
            if rest % f == 0:
                factors.append(f)
                while rest % f == 0:
                    rest //= f
        if rest > 1:
            factors.append(rest)
        return factors

    def visit(path):
        start = path[0]
        for q in neighbors(path[-1]):
            if q == start:
                yield tuple(path)
            elif len(path) < length and q > start and q not in path:
                yield from visit(path+[q])

    for start in primes:
        if start > bound:
            break
        yield from visit([start])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('length', type=int, choices=range(1, 21))
    k = parser.parse_args().length
    for cycle in enumerate_cycles(k):
        print(len(cycle), *cycle)
