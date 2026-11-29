"""Certify the ten positive Fermat indices below the general 2^11 cutoff."""
from collections import Counter
from fractions import Fraction
from math import prod
from pathlib import Path
import json

from audit import extensions
from check_small import verify_primes

GRAPHS = Path(__file__).resolve().parents[1] / "erdos1052-fermat-core" / "many-fermat-graphs"


def forced_factors(index):
    data = json.loads((GRAPHS / f"F-{index}.json").read_text())
    assert data["index"] == index
    certified = verify_primes(data["primes"]) | {2, 31, 61}
    roots = [int(p) for p in data["roots"]]
    assert len(set(roots)) == len(roots)
    assert all(p in certified and pow(2, 2**index, p) == p-1 for p in roots)
    shifts = {int(p): list(map(int, children)) for p, children in data["children"].items()}
    shifts.update({61: [2, 31], 31: [2, 2, 2, 2, 2]})

    demand = Counter(roots + [61])
    pending = set(demand) - {3}
    support = set()
    while pending:
        p = pending.pop()
        if p in support:
            continue
        support.add(p)
        children = shifts[p]
        assert p > 3 and p in certified
        assert prod(children) == p+1 and set(children) <= certified
        for child in children:
            if child != 2:
                demand[child] += 1
                if child != 3:
                    pending.add(child)
    return demand, support


def run_layer(index):
    demand, support = forced_factors(index)
    if demand[3] > 5 or any(demand[p] > 1 for p in support):
        print(f"t={index}: shifted prime demands exceed capacity")
        return
    labels = (3,) * (5-demand[3])
    ratio = prod(Fraction(p+1, p) for p in support)
    states = [(labels, ratio)]
    for level in range(2, 71):
        states = [new for labels, ratio in states
                  for new in extensions(level, labels, ratio, support, 0)]
        if not states:
            print(f"t={index}: exhausted through 2^{level+1}-1")
            return
    raise AssertionError(f"Unresolved case at index {index}")


if __name__ == "__main__":
    for index in range(1, 11):
        run_layer(index)
