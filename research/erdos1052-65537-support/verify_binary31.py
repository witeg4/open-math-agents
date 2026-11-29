"""Exclude 31 from the binary multiplier at every possible support size."""
from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path
import json

from replay import W, cases


def main():
    data = json.loads(Path(__file__).with_name("binary-31.json").read_text())
    roots = data["roots"]
    certs = data["primes"]

    @lru_cache(None)
    def prime(q):
        if q < 20_000_000:
            return q >= 2 and all(q % k for k in range(2, isqrt(q) + 1))
        a, factors = certs[str(q)]
        return (prod(p ** e for p, e in factors) == q - 1 and pow(a, q - 1, q) == 1
                and all(1 < p < q and e >= 1 and prime(p) and pow(a, (q - 1) // p, q) != 1
                        for p, e in factors))

    assert prod(roots) == 65536 ** 31 + 1
    assert W in roots and all(prime(q) for q in roots)
    extra = sorted(set(roots) - {W})
    assert len(extra) == 6 and extra[0] == 5953
    # An odd exponent would propagate the indicated divisor of p+1.
    forbidden = {13, 37, 61, 17}
    for p, child in zip(extra[:5], [13, 3, 37, 61, 3]):
        assert (p + 1) % child == 0 and (child == 3 or child in forbidden)
        assert child != 3 or p != 5
    last = extra[-1]
    child = 1256731051
    assert prime(child) and (last + 1) % child == 0 and (child + 1) % 17 == 0
    named = {r for _, r in cases}
    assert named.isdisjoint(set(extra) | {child, W}) and child not in roots
    # W, a named repeated prime, the first five vertices, and either the
    # final vertex or its child must repeat. The support then has at least eight.
    for chosen in (last, child):
        for r in named:
            assert len(set([W, r, *extra[:5], chosen])) == 8
    floor = Fraction(W + 1, W - 2 - 8) * Fraction(5954, 5953 - 2 - 8)
    assert floor > Fraction(2101, 2097)
    print("31 cannot divide a/16 for any admissible support. All prime and successor certificates verified.")


if __name__ == "__main__":
    main()
