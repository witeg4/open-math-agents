"""Verify the prime-pair certificate directly, independently of the CRT construction."""
from collections import defaultdict
import json
from math import isqrt
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def main():
    data = json.loads(Path(__file__).with_name("fermat-consecutive-block.json").read_text())
    a, period = int(data["start"]), int(data["period"])
    assert 0 <= a < period
    assert data["length"] == 32 and data["minimum"] == 10
    pairs = defaultdict(list)
    for row in data["rows"]:
        j, ell, q = row["offset"], row["core_prime"], row["root"]
        assert prime(ell) and prime(q) and ell > 2 and q > 2
        assert (q + 1) % ell**2 == 0
        assert pow(2, a + j, q) == q - 1
        assert pow(2, period, q) == 1
        pairs[j].append((ell, q))
    assert set(pairs) == set(range(1, 33))
    for matches in pairs.values():
        assert len(matches) == 10
        assert len({p for pair in matches for p in pair}) == 20
    print("Verified 32 successive exponents, each with 10 disjoint prime pairs.")
    print("Digits in period:", len(str(period)))


if __name__ == "__main__":
    main()
