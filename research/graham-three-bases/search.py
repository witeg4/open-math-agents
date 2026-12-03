"""Find the first integer at or above a bound obeying the digit caps in bases 3, 5 and 7."""
import argparse
import re
from contextlib import nullcontext
from functools import lru_cache

from gmpy2 import mpz


@lru_cache(maxsize=4096)
def place_value(base, exponent):
    return mpz(base)**exponent


def ceiling(x, base, bad_digits):
    digits = x.digits(base)
    bad = bad_digits.search(digits)
    if bad is None:
        return x, 0
    # Keep the longest valid prefix that can be increased. Below that place
    # every digit may be zero without violating any cap.
    i = bad.start()-1
    largest = str((base-1)//2)
    while i >= 0 and digits[i]==largest:
        i -= 1
    if i<0:
        return place_value(base,len(digits)), len(digits)
    prefix = mpz(digits[:i+1],base)+1
    places = len(digits)-i-1
    return prefix*place_value(base,places), places


CHECKS = [(3,re.compile('[2]')),(5,re.compile('[34]')),(7,re.compile('[456]'))]


def first(bound, max_steps, trace=None):
    x = mpz(bound)
    for step in range(max_steps):
        leaps = [(ceiling(x, b, regex), b) for b, regex in CHECKS]
        (y, places), base = max(leaps)
        if x == y:
            return x,step
        if trace is not None:
            print(base, places, file=trace)
        x = y
    raise RuntimeError(f'search step limit at decimal length {len(x.digits())}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('decimal_exponent',type=int)
    parser.add_argument('--max-steps',type=int,default=5_000_000)
    parser.add_argument('--trace', help='write base and place for each exclusion interval')
    args = parser.parse_args()
    output = open(args.trace, 'w') if args.trace else nullcontext()
    with output as trace:
        answer,steps = first(mpz(10)**args.decimal_exponent,args.max_steps,trace)
    print(steps)
    print(answer.digits())
