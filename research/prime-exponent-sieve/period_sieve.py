"""Count exponent classes left by prime divisors below 10,000."""
from math import gcd, isqrt

def primes_below(bound):
    return [p for p in range(5, bound) if all(p % d for d in range(2, isqrt(p) + 1))]

def surviving(period, primes):
    alive = bytearray([1]) * period
    for p in primes:
        if pow(3, period, p) != 1:
            continue
        residue = 32 % p
        for r in range(period):
            if residue in (1, p - 1):
                alive[r] = 0
            residue = residue * 3 % p
    return alive

def coprime_offsets(r, count):
    """Choose exponents in one class whose neighbor products share no divisor."""
    chosen = []
    center = 32 * 3**r
    for t in range(120):
        product = center**2 - 1
        if all(gcd(product, past) == 1 for _, past in chosen):
            chosen.append((t, product))
            if len(chosen) == count:
                return [offset for offset, _ in chosen]
        center *= 3**60
    raise ValueError(f"Only {len(chosen)} pairwise coprime samples found for {r}")

if __name__ == "__main__":
    primes = primes_below(10_000)
    for period in (60, 420, 2520, 27720, 360360):
        alive = surviving(period, primes)
        count = sum(alive)
        assert alive[4]
        print(f"{period:>6} {count:>6} {count / period:.4%}")
    # A prime dividing a fixed neighbor throughout k = 6 mod 60 would divide
    # both neighbor values at k = 6 and 66. Neither pair has a common factor.
    print("GCDs at exponents 6 and 66:", [gcd(32*3**6+s, 32*3**66+s) for s in (-1, 1)])
    for r in (12, 16, 24, 28, 36, 48, 52):
        print(f"Class {r}, pairwise coprime witness offsets:", coprime_offsets(r, 16))
