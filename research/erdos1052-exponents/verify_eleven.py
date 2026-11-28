"""Independently verify the supplied prime-divisor obstruction witnesses."""
from csv import DictReader
from math import isqrt
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def main():
    path = Path(__file__).with_name("exponent-eleven-witnesses.csv")
    divisors = set()
    with path.open() as source:
        for line, row in enumerate(DictReader(source), start=2):
            d = int(row["forbidden_divisor"])
            p = int(row["forced_seed_prime"])
            q = int(row["repeated_prime"])
            if not (1000 < d <= 200000 and d % 3 == 1 and prime(d)
                    and d not in divisors and 661 < p <= 5000000 and prime(p)
                    and (2**d + 1) % p == 0 and q in (67, 661, 17, 331, 83, 7)
                    and (p + 1) % q == 0):
                raise ValueError(f"Invalid witness on line {line}")
            divisors.add(d)
    if len(divisors) != 412:
        raise ValueError(f"Expected 412 distinct prime divisors, found {len(divisors)}")
    print("Verified 412 distinct prime-divisor obstructions.")


if __name__ == "__main__":
    main()
