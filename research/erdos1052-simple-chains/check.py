"""Verify simple-prime ascent and every subset capacity in Wall's five examples."""
from fractions import Fraction
from itertools import combinations
from math import prod


def factor(n):
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p,0)+1
            n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        result[n] = 1
    return result


def root_of(p, simple, donors):
    chain = [p]
    while donors[p] in simple:
        parent = donors[p]
        assert 2*p <= parent+1 and (parent+1) % (p*p)
        chain.append(parent)
        p = parent
    return chain, donors[p]


def check(n):
    powers = factor(n)
    shifts = {p: p**e+1 for p,e in powers.items()}
    assert prod(shifts.values()) == 2*n
    simple = sorted(p for p,e in powers.items() if p != 2 and e == 1)
    donors = {}
    for p in simple:
        sources = [r for r,w in shifts.items() if w % p == 0]
        assert len(sources) == 1
        donors[p], = sources
        assert shifts[donors[p]] % (p*p)
    chains = [root_of(p, simple, donors) for p in simple]
    for size in range(len(simple)+1):
        for subset in combinations(simple, size):
            halves, binary_factor = [], 1
            for p in subset:
                shift = p+1
                twos = shift & -shift
                halves.append(shift//twos)
                binary_factor *= twos
            inside = {p for p in subset if donors[p] in subset}
            roots = set(subset)-inside
            outgoing = prod(halves)//prod(inside)
            assert outgoing*prod(inside) == prod(halves)
            # Every odd prime outside the subset supplied by it divides outgoing,
            # counting its full multiplicity.
            assert outgoing == prod(q**e for q,e in factor(prod(halves)).items() if q not in subset)
            richness = Fraction(binary_factor*outgoing,prod(roots))
            assert richness == prod(Fraction(p+1,p) for p in subset)
            assert 1 <= richness <= 2
    deepest = max(chains, key=lambda path: len(path[0]), default=([],None))
    targets = [q for q,e in powers.items() if q>=7 and e>=2
               and sum((p+1)%q==0 for p in simple)==1
               and any((p+1)%q==0 and (p+1)%(q*q) for p in simple)]
    print(n,len(simple),2**len(simple),deepest,targets)


if __name__ == "__main__":
    for n in [6,60,90,87360,146361946186458562560000]:
        check(n)
