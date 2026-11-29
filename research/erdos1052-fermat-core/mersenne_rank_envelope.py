"""Upper bounds for Fermat-factor counts in a unitary-perfect completion.
Composite Mersenne numbers are discarded only by failure of a necessary test.
"""
from math import isqrt
import argparse


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def possible(p):
    if p == 2:
        return True
    modulus = (1 << p) - 1
    # Any single proper divisor proves compositeness.
    for k in range(1, 257):
        r = 2 * k * p + 1
        if r >= modulus:
            break
        if r % 8 in (1, 7) and pow(2, p, r) == 1:
            return False
    state = 4
    for _ in range(p - 2):
        square = state * state
        # 2^p = 1 modulo 2^p-1. Fold once: the result is < 2*modulus.
        state = (square & modulus) + (square >> p) - 2
        if state >= modulus:
            state -= modulus
        if state < 0:
            state += modulus
    return state == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", type=int, default=4096)
    args = parser.parse_args()
    cutoff = args.cutoff
    assert cutoff >= 2
    candidates = [p for p in range(2, cutoff + 1) if prime(p) and possible(p)]
    print("Possible Mersenne exponents through", cutoff, candidates, flush=True)
    # If m excess factors occur, their exponent sum is at most 2^t+1.
    # Beyond the tested range keep every prime exponent, irrespective of primality of 2^p-1.
    for t in (5, 8, 10, 11, 12, 13, 15, 19, 25):
        budget = (1 << t) + 1
        subtotal = count = 0
        for p in candidates:
            if subtotal + p > budget:
                break
            subtotal += p
            count += 1
        else:
            p = cutoff + 1
            while subtotal + p <= budget:
                if prime(p):
                    subtotal += p
                    count += 1
                p += 1
        print(f"t={t}: at most {count} binary-seed factors beyond Omega(c)", flush=True)


if __name__ == "__main__":
    main()
