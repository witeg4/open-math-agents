"""Generate exact divisibility and mod-eight certificates for the positive Euler branch."""
import argparse
import gmpy2
from flint import fmpq


def floor_at(index):
    val = -fmpq.bernoulli(index + 1) / (index + 1)
    return gmpy2.mpz(int(val.p)) // int(val.q)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('first', type=int)
    parser.add_argument('last', type=int)
    args = parser.parse_args()
    if args.first % 4 != 3 or args.first < 35 or args.last < args.first:
        parser.error('start at an eligible index at least 35')
    small = gmpy2.primorial(2000)
    medium = gmpy2.primorial(5_000_000)
    extended = gmpy2.primorial(50_000_000)
    print('index\tcertificate\tvalue', flush=True)
    for index in range(args.first, args.last+1, 4):
        number = floor_at(index)
        kind, value = 'unresolved', 0
        for product in (small, medium, extended):
            divisor = gmpy2.gcd(number, product)
            if 1 < divisor < number:
                kind, value = 'divisor', int(divisor)
                break
        else:
            if number % 8 in (3, 5):
                kind, value = 'Euler-residue', int(number % 8)
        print(index, kind, value, sep='\t', flush=True)


if __name__ == '__main__':
    main()
