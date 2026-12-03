"""Recheck the cycle census by searching divisors that can return to the start."""
from functools import lru_cache
from math import isqrt
from cycles import enumerate_cycles, primes_through


def verify(limit):
    bound = limit * 2**(limit-1)
    small = primes_through(bound)
    known = set(small)

    @lru_cache(maxsize=250000)
    def prime(n):
        if n <= bound:
            return n in known
        # The candidates here are odd and less than 2^limit times bound.
        return all(n % d for d in range(3, isqrt(n)+1, 2))

    def search(root, path):
        n = 2*path[-1]-1
        for d in range(1, min(isqrt(n), n//root)+1, 2):
            if n % d:
                continue
            for q in {d, n//d}:
                if q < root or not prime(q):
                    continue
                if q == root:
                    yield tuple(path)
                elif len(path) < limit and q not in path:
                    yield from search(root, path+[q])

    actual = {cycle for start in small for cycle in search(start,[start])}
    expected = set(enumerate_cycles(limit))
    assert actual == expected
    return sorted(actual)


if __name__ == '__main__':
    import sys
    for cycle in verify(int(sys.argv[1])):
        print(cycle)
