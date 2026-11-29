"""Replay the available exclusions when the third exponent is 16 modulo 32."""
from functools import lru_cache
from pathlib import Path
from math import isqrt, prod
import gzip
import json
from elliptic_certificate import check_chain
from verify_third import INTERVALS, K, OCCUPIED, W, primes


def verify(data):
    certs = data['primes']
    paths = data['paths']

    @lru_cache(None)
    def prime(q):
        if q < 20_000_000:
            return q >= 2 and all(q % k for k in range(2, isqrt(q)+1))
        if str(q) in data['elliptic']:
            return check_chain(q, data['elliptic'][str(q)], prime)
        a, factors = certs[str(q)]
        return (prod(p**e for p,e in factors) == q-1 and pow(a,q-1,q) == 1
                and all(e >= 1 and 1 < p < q and prime(p) and pow(a,(q-1)//p,q) != 1
                        for p,e in factors))

    ps = primes(max(hi for lo,hi in INTERVALS.values()))
    counts = {}
    for r, (lo,hi) in INTERVALS.items():
        candidates = {y for y in ps if lo <= y <= hi and y not in (r,W)}
        omitted = 0
        for y in candidates:
            rec = paths.get(str(y))
            if rec and rec[0] == 'cases':
                rec = rec[1].get(str(r))
            if not rec:
                omitted += 1
                continue
            kind, endpoint, *remainder = rec
            if kind == 'direct':
                assert endpoint > 2 and endpoint % 2 and endpoint % 3 == 2
                assert pow(y,16,endpoint) == endpoint-1
                continue
            path = remainder[0] + [endpoint]
            assert all(prime(p) for p in path)
            assert pow(y,16,path[0]) == path[0]-1
            for p,q in zip(path,path[1:]):
                assert p >= 2100 and p not in (W,r,y) and (p+1) % q == 0
            if kind == 'forbidden':
                assert 2 < endpoint < 2100 and endpoint not in K
            elif kind == 'small-next':
                assert len(path) >= 2 and 2 < endpoint < 2100
                assert endpoint not in K or (endpoint in OCCUPIED and OCCUPIED[endpoint] != path[-2])
            elif kind == 'residue':
                assert endpoint % 3 == 2 and endpoint not in (2,5,W,r,y)
            else:
                assert kind == 'shared' and endpoint in K and len(path) >= 3
                other = remainder[1]
                assert other in path[:-2] and other != path[-2] and (other+1) % endpoint == 0
        counts[r] = omitted
        print(f'{r}: {len(candidates) - omitted} of {len(candidates)} profiles excluded')
    print(f'{sum(counts.values())} profiles remain after the certified screen.')
    return counts


if __name__ == '__main__':
    raw = Path(__file__).with_name('four-screen.json.gz').read_bytes()
    verify(json.loads(gzip.decompress(raw)))
