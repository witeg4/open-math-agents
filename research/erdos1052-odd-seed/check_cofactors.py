"""Replay the odd-valuation and exact-order witnesses for odd exponents through 127."""
from collections import Counter
import importlib.util
import json
from math import isqrt, prod
from pathlib import Path


def valuation(n, prime):
    exponent = 0
    while n % prime == 0:
        n //= prime
        exponent += 1
    return exponent


def verify(directory):
    spec = importlib.util.spec_from_file_location("fixed_core_checker", directory / "check_small.py")
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    data = json.loads((directory / "small-exponents.json").read_text())
    primes = checker.verify_primes(data["primes"])
    seeds = {}
    for row in data["cases"]:
        factors = list(map(int, row["seed_factors"]))
        assert set(factors) <= primes and prod(factors) == 2**row["a"] + 1
        seeds[row["a"]] = Counter(factors)

    eligible = [p for p in range(5, 128, 6) if all(p % d for d in range(2, isqrt(p) + 1))]
    witnessed = 0
    examples = {}
    for a in range(1, 128, 2):
        chosen = set()
        for ell in (p for p in eligible if a % p == 0):
            d = ell
            while a % d == 0:
                previous = seeds[d // ell]
                assert all(seeds[d][p] >= v for p, v in previous.items())
                quotient = seeds[d] - previous
                q = next(p for p, v in sorted(quotient.items()) if p % 3 == 2 and v % 2)
                assert q not in previous
                assert pow(-2, d, q) == 1 and pow(-2, d // ell, q) != 1
                assert seeds[a][q] == seeds[d][q] + valuation(a // d, q)
                assert q > d and q not in chosen
                if a % q:
                    assert seeds[a][q] % 2 == 1
                chosen.add(q)
                if a in (25, 55):
                    examples[a, d] = q, seeds[a][q]
                witnessed += 1
                d *= ell
    assert examples[25, 5] == (11, 1) and examples[25, 25] == (251, 1)
    assert examples[55, 5] == (11, 2) and examples[55, 11] == (683, 1)
    return witnessed


if __name__ == "__main__":
    certificate_directory = Path(__file__).resolve().parent.parent / "erdos1052-fixed-243"
    print("Verified exponent/layer pairs:", verify(certificate_directory))
