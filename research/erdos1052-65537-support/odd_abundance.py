"""Exact abundance search with three fixed repeated odd primes."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod
from collections import Counter
W = 65537
TARGET = F(4196191, 4194304)
SAT = (3, 5, 7, 19)

def ceiling(x):
    return F(x + 1, x - 1)

@lru_cache(maxsize=400000)
def probable(p):
    return p >= 2100 and all(((p + 1) % q for q in SAT)) and all((pow(a, p - 1, p) == 1 for a in (2, 3, 5, 7)))

def test(rp, y, rx, forced, tags0):
    R = {W, rp, y}
    H = 1 << 72
    initial = prod((F(p + 1, p) for p in forced))
    base = (1 + F(1, 2 ** 512)) ** 2 * (1 + F(1, rp ** rx)) * (1 + F(1, y ** 3))
    ds = [1]
    for v in sorted(R):
        old = ds[:]
        power = v
        while power <= H:
            ds.extend((p * power for p in old if p * power <= H))
            power *= v
    ds.sort()

    def possible(p):
        return p not in R and p not in forced and probable(p)
    tail = 2 * prod((F(v, v - 1) for v in R))
    terminals = []
    for d in ds:
        k = (H // d).bit_length() - 1
        if not k:
            continue
        tail -= F(2 * ((1 << k) - 1), d << k)
        terminals.extend((p for i in range(1, k + 1) if possible((p := ((d << i) - 1)))))
    assert 0 < tail < 1

    @lru_cache(None)
    def terminal(L):
        return prod((ceiling(p) for p in terminals if p >= L), start=1 / (1 - tail))

    @lru_cache(None)
    def candidates(L, tags):
        parts = [1]
        for q in tags:
            parts.extend((q * d for d in parts[:] if q * d < L))
        pairs = []
        for d in parts:
            for w in ds:
                base = d * w
                if base >= L:
                    break
                p = (base << (L // base).bit_length()) - 1
                if L <= p < 2 * L and possible(p):
                    pairs.append((p, d))
        return sorted(pairs)

    @lru_cache(None)
    def weight(q):
        worst = ceiling(34 * q - 1)
        for i in range(1, 17):
            p = 2 * i * q - 1
            if ceiling(p) <= worst:
                break
            if possible(p):
                worst = ceiling(p)
                break
        return worst

    @lru_cache(None)
    def capacity(L, tags):
        cut = {q: min(16 * L, 2 * q * L - 1) for q in tags}
        if 16 * L <= H:
            for i in range(4):
                for (p, d) in candidates(L << i, tags):
                    if d > 1:
                        q = min((v for v in tags if d % v == 0))
                        cut[q] = min(cut[q], p)
        else:
            cut = {q: L for q in tags}
        return prod((min(weight(q), ceiling(max(L, 2 * q - 1, cut[q]))) for q in tags))
    seen = Counter()

    def visit(L, tags, value):
        seen['visited'] += 1
        if seen['visited'] > 180:
            raise AssertionError('state limit')
        if value >= TARGET:
            seen['lower'] += 1
            return
        gap = TARGET / value - 1
        floor = 1 + gap.denominator // gap.numerator
        L = max(L, 1 << floor.bit_length() - 1)
        if value * base * terminal(L) * capacity(L, tags) < TARGET:
            seen['upper'] += 1
            return
        if 2 * L > H:
            raise AssertionError('height limit')
        pool = prod(tags)
        pairs = candidates(L, tags)
        for k in range(len(pairs) + 1):
            for chosen in combinations(pairs, k):
                spent = prod((d for (p, d) in chosen))
                if pool % spent:
                    continue
                remain = pool // spent
                nexttags = [p for (p, d) in chosen]
                for q in tags:
                    if remain % q == 0:
                        nexttags.append(q)
                        remain //= q
                assert remain == 1
                visit(2 * L, tuple(sorted(nexttags)), value * prod((F(p + 1, p) for (p, d) in chosen), start=F(1)))
    visit(2048, tuple(tags0), F(initial))
    return dict(seen)

def main():
    from verify_third import INTERVALS, OCCUPIED, K, fact
    counts = []
    for r in INTERVALS:
        for y in [3967, 37633, 63463, 63487] if r == 70657 else [3967, 37633]:
            spent = set(OCCUPIED)
            forced = set()
            work = [p for (p, e) in fact(y + 1)]
            while work:
                p = work.pop()
                if p in (2, W, r, y):
                    continue
                assert p not in spent
                spent.add(p)
                if p not in K:
                    forced.add(p)
                    work.extend((q for (q, e) in fact(p + 1)))
            tags = tuple(sorted({31, 223, 607} - spent))
            rx = {14379237889: 16, 70657: 32, 341114881: 16, 170557441: 64}[r]
            answer = test(r, y, rx, tuple(sorted(forced)), tags)
            counts.append(answer['visited'])
            print(r, y, answer['visited'], 'states exhausted.')
    assert len(counts) == 10
    print(sum(counts), 'states in all.')
if __name__ == '__main__':
    main()
