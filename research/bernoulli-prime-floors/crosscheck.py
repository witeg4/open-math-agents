"""Bound the positive zeta series by integer arithmetic and certify its scaled floor."""
import argparse
import csv
from time import monotonic

import gmpy2
from flint import arb, ctx


def series_floor(index):
    m = index+1
    ctx.prec = 100
    # The upper binary exponent of the scale gives a working precision independent
    # of the candidate generated from the Bernoulli numerator.
    approx = 2*arb.fac_ui(m-1)/(2*arb.pi())**m
    bits = int((approx.log()/arb(2).log()).ceil().unique_fmpz())+128
    Q = gmpy2.mpz(1)<<bits
    J = int(gmpy2.iroot(Q, m-1)[0])+1
    total = sum(Q//(gmpy2.mpz(j)**m) for j in range(1, J+1))
    # Integral tail: sum_{j>J} j^(-m) <= J^(1-m)/(m-1) <= 1/Q.
    ctx.prec = bits+40
    scale = 2*arb.fac_ui(m-1)/(2*arb.pi())**m
    low = (scale*int(total)/int(Q)).floor().unique_fmpz()
    high = (scale*int(total+J+1)/int(Q)).floor().unique_fmpz()
    if low is None or high is None or low != high:
        raise ArithmeticError(f'inconclusive floor bounds at index {index}')
    return gmpy2.mpz(int(low))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('table')
    parser.add_argument('--all', action='store_true')
    args = parser.parse_args()
    from screen import floor_at
    start = monotonic()
    with open(args.table, newline='') as source:
        for i,row in enumerate(csv.DictReader(source, delimiter='\t')):
            if not args.all and row['certificate'] != 'unresolved' and i not in (0,499,999):
                continue
            index = int(row['index'])
            candidate = series_floor(index)
            value = int(row['value'])
            if row['certificate'] == 'divisor' and not (1 < value < candidate and candidate % value == 0):
                raise ArithmeticError(f'invalid divisor at {index}')
            if row['certificate'] == 'Euler-residue' and not (candidate % 8 == value and value in (3,5)):
                raise ArithmeticError(f'invalid Euler residue at {index}')
            if candidate != floor_at(index):
                raise ArithmeticError(f'Bernoulli/series mismatch at {index}')
            print(index, 'verified', round(monotonic()-start,1), flush=True)


if __name__ == '__main__':
    main()
