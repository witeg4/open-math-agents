"""Check the candidate forced by the odd balance at each binary exponent below 128."""
from collections import Counter
import json
from math import gcd, prod
from pathlib import Path


def verify_primes(certificates):
    verified = set()
    for name in sorted(certificates, key=int):
        p = int(name)
        row = certificates[name]
        factors = list(map(int, row["factors"]))
        if p == 2:
            assert not factors
        else:
            assert p > 2 and prod(factors) == p - 1 and set(factors) <= verified
            witness = row["w"]
            assert pow(witness, p - 1, p) == 1
            assert all(gcd(pow(witness, (p - 1) // r, p) - 1, p) == 1 for r in factors)
        verified.add(p)
    return verified


def check_case(row, primes):
    a = row["a"]
    seed = list(map(int, row["seed_factors"]))
    assert prod(seed) == 2**a + 1 and set(seed) <= primes
    demand = Counter(seed + [61])
    todo = set(demand) - {3}
    support = set()
    while todo:
        p = todo.pop()
        if p in support:
            continue
        assert p > 3 and p in primes
        support.add(p)
        children = list(map(int, row["shifts"][str(p)]))
        assert set(children) <= primes and prod(children) == p + 1
        for child in children:
            if child != 2:
                demand[child] += 1
                if child != 3:
                    todo.add(child)
    assert support == set(map(int, row["shifts"]))
    if demand[3] != 5 or any(demand[p] != 1 for p in support):
        return
    n = 2**a * 243 * prod(support)
    assert (2**a + 1) * 244 * prod(p + 1 for p in support) != 2 * n


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("small-exponents.json").read_text())
    primes = verify_primes(data["primes"])
    assert sorted(row["a"] for row in data["cases"]) == list(range(1, 128))
    for case in data["cases"]:
        check_case(case, primes)
    print(f"All 127 exponents excluded; {len(primes)} distinct primes certified.")
