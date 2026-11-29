"""Check the short interval used in the odd-exponent proof."""
from math import prod, isqrt

small_labels = [31, 223, 607]
candidates = [3967, 7933, 8191, 16381, 19423]
budget = 2**15 * prod(small_labels + candidates)
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

survivors = [p for p in range(2100, 24990) if budget % (p + 1) == 0 and prime(p)]
assert survivors == candidates
print('Primes in the interval whose successor divides the budget:', survivors)
