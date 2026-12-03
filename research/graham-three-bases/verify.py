"""Independently verify interval exclusions and base digits with Python integers."""
import argparse
import gzip
import sys
from functools import lru_cache
from pathlib import Path


@lru_cache(maxsize=4096)
def power(base, exponent):
    return base ** exponent


def verify(exponent, trace, result):
    x = 10 ** exponent
    expected_steps, expected_decimal = result.read_text().splitlines()
    steps = 0
    open_trace = gzip.open if trace.suffix == '.gz' else open
    with open_trace(trace, 'rt') as stream:
        for line in stream:
            base, places = map(int, line.split())
            if base not in (3, 5, 7) or places < 1:
                raise ValueError(f'invalid interval at line {steps + 1}')
            width = power(base, places)
            offset = x % width
            # Any number with allowed bottom digits has residue <= (width-1)/2.
            if 2 * offset <= width - 1:
                raise ValueError(f'unjustified exclusion at line {steps + 1}')
            x += width - offset
            steps += 1
    if steps != int(expected_steps) or x != int(expected_decimal):
        raise ValueError('trace endpoint or length differs from the stated result')
    lengths = []
    for base in (3, 5, 7):
        n = x
        length = 0
        while n:
            n, digit = divmod(n, base)
            if 2 * digit >= base:
                raise ValueError(f'forbidden digit at position {length} in base {base}')
            length += 1
        lengths.append(length)
    print(f'10^{exponent}: verified {steps} exclusion intervals; '
          f'{len(expected_decimal)} decimal digits; base 3, 5, 7 lengths {lengths}')


if __name__ == '__main__':
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('decimal_exponent', type=int)
    parser.add_argument('trace', type=Path)
    parser.add_argument('result', type=Path)
    args = parser.parse_args()
    verify(args.decimal_exponent, args.trace, args.result)
