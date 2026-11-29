"""Replay the ordinary-prime and dyadic obstructions and count their union."""
from collections import defaultdict
import gzip
import json
from pathlib import Path

from check_census import primes_upto
from density import density, SCALE, SMALL
from verify_early import verify as verify_lucas_paths
from verify_heights import verify as verify_order_paths
from verify_sieve import prove

def main(directory):
    data = json.loads(gzip.decompress((directory / 'sieve-million.json.gz').read_bytes()))
    maximum = data['maximum']
    heights = set()
    for filename in ('dyadic.json', 'dyadic500.json'):
        heights.update(verify_order_paths(json.loads((directory / filename).read_text())))
    for filename in ('small-dyadic.json', 'wide.json'):
        heights.update(verify_lucas_paths(directory / filename))

    groups = defaultdict(list)
    covered = bytearray(maximum + 1)
    for key, certificate in data['facts'].items():
        j = int(key)
        prove(j, certificate)
        k = (j & -j).bit_length() - 1
        groups[k].append(j >> k)
        if j == 1 << k:
            heights.add(k)
        for exponent in range(j, maximum + 1, 2*j):
            covered[exponent] = 1
    assert sum(covered) == data['eliminated']
    for k in heights:
        j = 1 << k
        for exponent in range(j, maximum + 1, 2*j):
            covered[exponent] = 1

    primes = primes_upto(maximum)
    lower = 0
    for k in sorted(groups.keys() | heights):
        local = SCALE if k in heights else density(groups[k], primes, SMALL)
        lower += local // (1 << (k + 1))
    print('Entire dyadic classes', len(heights), sorted(heights))
    print('Excluded through', maximum, sum(covered), 'unresolved', maximum - sum(covered))
    print('Lower natural density in units of 10^-15', lower)

if __name__ == '__main__':
    main(Path(__file__).resolve().parent)
