"""Resolve survivors with exact modular tests. Emits a checksum for each large residue."""
import argparse
import csv
import hashlib
from concurrent.futures import ProcessPoolExecutor
from time import monotonic

import gmpy2

from screen import floor_at


def certificate(index):
    start = monotonic()
    n = floor_at(index)
    r = gmpy2.powmod(2, (n-1)//2, n)
    if r != 1:
        kind, base = 'half-power', 2
    else:
        for base in (3, 5, 7, 11, 13):
            r = gmpy2.powmod(base, n-1, n)
            if r != 1:
                kind = 'Fermat-witness'
                break
        else:
            return index, 'unresolved', 0, '-', round(monotonic()-start, 1)
    data = int(r).to_bytes((r.bit_length()+7)//8, 'big')
    return index, kind, base, hashlib.sha256(data).hexdigest(), round(monotonic()-start, 1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('table')
    parser.add_argument('--skip', type=int, nargs='*', default=[])
    parser.add_argument('--workers', type=int, default=1)
    args = parser.parse_args()
    with open(args.table, newline='') as source:
        rows = csv.DictReader(source, delimiter='\t')
        indices = [int(r['index']) for r in rows if r['certificate'] == 'unresolved'
                   and int(r['index']) not in args.skip]
    print('index\tcertificate\tbase\tresidue_sha256\tseconds', flush=True)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for result in pool.map(certificate, indices):
            print(*result, sep='\t', flush=True)


if __name__ == '__main__':
    main()
