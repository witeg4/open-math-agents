"""Cross-check bounded primitive ternary layers using exact integer arithmetic."""
from collections import defaultdict
from math import gcd, isqrt, prod
import argparse


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p) // p + 1)
    return [p for p in range(2, n + 1) if sieve[p]]


def distinct_factors(n, primes):
    out = []
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        out.append(n)
    return out


def check(limit, maximum):
    primes = primes_upto(max(limit, maximum))
    tested = [q for q in primes if 3 < q <= limit]
    product = prod(tested)
    primitive = defaultdict(list)
    for q in tested:
        order = q-1
        for p in distinct_factors(q-1, primes):
            while order % p == 0 and pow(3, order//p, q) == 1:
                order //= p
        if order % 2 or order//2 > maximum:
            continue
        j = order//2
        assert pow(3, j, q) == q-1
        if q % 3 == 2:
            assert j % 2 == 0 and (q-1) % (4*j) == 2*j
        primitive[j].append(q)
    layers = {}
    full = isolated = companion = sharp = excluded = 0
    examples = {}
    for j in range(1, maximum+1):
        seed = 3**j + 1
        lower = prod(layers[d] for d in range(1,j) if j%d==0 and (j//d)%2)
        phi, remainder = divmod(seed, lower)
        assert remainder == 0
        layers[j] = phi
        if j == 1:
            continue
        block = phi//2 if phi%2==0 else phi
        assert phi % 3 == 1 and block % 2 == 1
        assert (phi % 2 == 0) == (j & (j-1) == 0)
        if phi % 2 == 0:
            assert block % 9 == 5 and phi == seed
        degenerate = [q for q in distinct_factors(j,primes) if q>3 and q<=limit and block%q==0]
        assert all(seed % (q*q) == 0 for q in degenerate)
        found = primitive[j]
        assert gcd(block, product) == prod(found)*prod(degenerate)
        minus = [q for q in found if q%3 == 2]
        for p,q in zip(minus[1:],minus):
            assert (p-q) % (12*j) == 0
            if p-q == 12*j:
                sharp += 1
                examples.setdefault('spacing attained',(j,q,p,12*j))
        sq = next((q for d in range(1,j+1) if j%d==0 and (j//d)%2
                   for q in primitive[d] if seed % (q*q) == 0), None)
        if sq:
            excluded+=1
            continue
        if prod(found) != block:
            continue
        full += 1
        if len(found) == 1:
            isolated += 1
            assert (found[0]+1)%9
        else:
            companion += 1
            if found[-1]%3 != block%3:
                assert any(q%3==2 for q in found[:-1])
                examples.setdefault('forced companion',(j,found,block))
    print(f'j=2..{maximum}, primes through {limit}; {sum(map(len,primitive.values()))} primitive prime/index incidences')
    print(f'{excluded} indices give an odd prime square at or below the prime cutoff')
    print(f'{full} other blocks completely factored below the cutoff: {isolated} isolated and {companion} shared')
    print(f'{sharp} consecutive residue-two pairs attain the exact 12j spacing')
    for label, record in examples.items():
        print(label,record)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prime-limit',type=int,default=1000000)
    parser.add_argument('--max-index',type=int,default=1500)
    args=parser.parse_args()
    check(args.prime_limit,args.max_index)
