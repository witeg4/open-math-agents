"""Exhaust a specified minimum residue size for a 69-point subset of [0,117)."""
import argparse
import csv
import re
import subprocess
from array import array
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path

CAPS = (17, 17, 16, 16, 16)
LENGTHS = (24, 24, 23, 23, 23)


def profiles(minimum):
    choices = (range(minimum, cap + 1) for cap in CAPS)
    for weights in product(*choices):
        if sum(weights) != 69 or min(weights) != minimum:
            continue
        reflected = tuple(weights[(1 - r) % 5] for r in range(5))
        if weights <= reflected:
            yield weights


def run_command(args, directory):
    subprocess.run(args, cwd=directory, check=True)


def prepare(directory, cases):
    source = Path(__file__).resolve().parent
    for name, cpp in [('solver', 'r5_fiber_exact.cpp'), ('generate', 'dense_fibers.cpp')]:
        run_command(['c++', '-O3', '-std=c++17', source / cpp, '-o', name], directory)
    # Generate every local mask of every weight actually used by a dense fiber.
    counts = {}
    for n in set(LENGTHS):
        low = min(weight for case in cases for r, weight in enumerate(case)
                  if r != case.index(min(case)) and LENGTHS[r] == n)
        path = directory / f'fiber-{n}.bin'
        run_command([directory / 'generate', str(n), str(low), path], directory)
        words = array('I')
        assert words.itemsize == 4
        words.frombytes(path.read_bytes())
        endpoint_bits = 1 | (1 << (n - 1))
        for endpoints in [False, True]:
            counts[n, endpoints] = Counter(bin(word).count('1') for word in words
                                           if not endpoints or word & endpoint_bits == endpoint_bits)
        assert max(counts[n, False]) == (17 if n == 24 else 16)
    return counts


def verify_witness(word, weights):
    assert len(word) == 117 and set(word) == {'0', '1'}
    assert tuple(word[r::5].count('1') for r in range(5)) == weights
    assert all(word[i] == '1' for i in [0, 1, 115, 116])
    assert all(any(word[a + j * d] == '0' for j in range(5))
               for d in range(1, 30) for a in range(117 - 4 * d))


def run(directory, minimum):
    cases = list(profiles(minimum))
    if not cases:
        raise ValueError('No profiles with the requested minimum')
    counts = prepare(directory, cases)
    jobs = []
    for index, weights in enumerate(cases):
        sparse = weights.index(minimum)
        sizes = sorted(counts[LENGTHS[r], r < 2][w] for r, w in enumerate(weights) if r != sparse)
        jobs.append((prod(sizes[:3]), index, weights, sizes))
    logs = directory / f'min-{minimum}'
    logs.mkdir(exist_ok=True)
    for triples, index, weights, sizes in sorted(jobs):
        path = logs / f'case-{index:02d}.log'
        lines = path.read_text().splitlines() if path.exists() else []
        if not lines or not lines[-1].startswith(('EXHAUSTED ', 'WITNESS ')):
            print('Searching', weights, 'dense triples', triples, flush=True)
            with path.open('w') as log:
                subprocess.run([directory / 'solver', *map(str, weights), '0', str(sizes[0])],
                               cwd=directory, stdout=log, check=True)
            lines = path.read_text().splitlines()
        if lines[-1].startswith('WITNESS '):
            word = lines[-1].split()[1]
            verify_witness(word, weights)
            print(weights, word, flush=True)
            return
        order = sorted(int(x.split('/')[1]) for x in lines[0].split()[2:])
        if order != sizes:
            raise ValueError(f'Incorrect local mask counts in {path}')
        result = re.fullmatch(r'EXHAUSTED 0 (\d+) of (\d+) triples (\d+) eligible (\d+)', lines[-1])
        if not result or tuple(map(int, result.groups()[:3])) != (sizes[0], sizes[0], triples):
            raise ValueError(f'Incomplete coverage in {path}')
        print('Exhausted', weights, 'dense triples', triples, flush=True)
    with (logs / 'coverage.csv').open('w') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(['case', 'r0', 'r1', 'r2', 'r3', 'r4', 'dense_triples'])
        for triples, index, weights, sizes in sorted(jobs, key=lambda row: row[1]):
            writer.writerow([index, *weights, triples])
    print('Exhausted all', len(jobs), 'profiles and', sum(j[0] for j in jobs), 'dense triples.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('minimum', type=int)
    parser.add_argument('workdir', type=Path)
    args = parser.parse_args()
    args.workdir.mkdir(parents=True, exist_ok=True)
    run(args.workdir.resolve(), args.minimum)
