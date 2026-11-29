"""Low exponents excluded when 41 does not occur to exponent two."""
from collections import Counter

from exponent_36 import PRIMES, verify

BOUND = 10**6
primes = [p for p in PRIMES if p*p <= BOUND]

if __name__ == "__main__":
    for a, expected_nodes in [(40, 11), (44, 3), (48, 35), (52, 13), (60, 17)]:
        counts = Counter()
        verify({}, {(41, 2)}, counts, a, BOUND, primes)
        assert counts["nodes"] == expected_nodes
        assert 2*(counts["product"]+counts["capacity"])-1 == expected_nodes
        print(a, dict(counts))
