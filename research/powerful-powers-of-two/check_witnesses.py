"""Verify larger prime factors that lift to exponent exactly one in the odd target."""
import argparse
import csv
from flint import fmpz


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('table')
    args = parser.parse_args()
    with open(args.table,newline='') as source:
        rows = list(csv.DictReader(source,delimiter='\t'))
    proved = set()
    for r in rows:
        p, d, q = (int(r[key]) for key in ('p', 'd', 'q'))
        assert p not in proved and p>=5 and fmpz(p).is_prime()
        assert d in (p, 3*p) and q>p and fmpz(q).is_prime()
        assert pow(2,d,q)==q-1 and pow(2,d,q*q)!=q*q-1
        proved.add(p)
    assert proved == {p for p in range(5, 1500) if fmpz(p).is_prime()}
    first_gap = 1500
    while not fmpz(first_gap).is_prime():
        first_gap += 1
    print(len(proved),'certified primes; first uncovered prime',first_gap)


if __name__ == '__main__':
    main()
