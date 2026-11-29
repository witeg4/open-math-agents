"""Exact rational dyadic certificate for the 3^5 branch with 367 present and 5503 absent."""
import argparse
from fractions import Fraction
from functools import lru_cache
from math import prod

REQUIRED = {23, 31, 61, 367}
TARGET = Fraction(243, 122)
BINARY_BOUND = 1 + Fraction(1, 2**128)
TRIAL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
                53, 59, 61, 67, 71, 73, 79, 83, 89, 97)


@lru_cache(maxsize=200000)
def possible_prime(value):
    """Only reject a number with an explicit compositeness test."""
    if value < 2:
        return False
    for prime in TRIAL_PRIMES:
        if value % prime == 0:
            return value == prime
    return pow(2, value - 1, value) == 1


@lru_cache(maxsize=30000)
def subset_products(labels):
    values = {1}
    for prime in labels:
        values.update(product * prime for product in tuple(values))
    return sorted(values)


@lru_cache(maxsize=10000)
def least_represented_root(labels):
    for divisor in subset_products(labels):
        root = 6 * divisor - 1
        if (root >= 2**34 + 1 and (root - 1) % 2**34 == 0
                and possible_prime(root)):
            return root
    return None


@lru_cache(maxsize=10000)
def remaining_ratio_bound(level, labels):
    low = 2**level
    least_root = max(2**34 + 1, 6 * low - 1)
    represented = least_represented_root(labels)
    if represented is not None:
        least_root = min(least_root, represented)
    root_ratio = Fraction(least_root + 1, least_root)
    label_ratio = Fraction(low + 1, low - 1) ** len(labels)
    mersenne_ratio = Fraction(low, low - 2)
    return BINARY_BOUND * root_ratio * label_ratio * mersenne_ratio


def extensions(level, labels, ratio, excluded):
    low = 2**level
    candidates = []
    for divisor in subset_products(labels):
        exponent = max(1, (low // divisor).bit_length())
        prime = (divisor << exponent) - 1
        if low <= prime < 2*low and prime not in excluded and possible_prime(prime):
            candidates.append((prime, divisor))

    def select(index, available_product, new_primes, partial_ratio):
        if partial_ratio >= TARGET:
            return
        if index == len(candidates):
            unused = []
            for prime in labels:
                if available_product % prime == 0:
                    unused.append(prime)
                    available_product //= prime
            if available_product != 1:
                # For a state of actual prime labels, exact division always finishes.
                return
            next_labels = tuple(sorted(unused + new_primes))
            if partial_ratio * remaining_ratio_bound(level + 1, next_labels) >= TARGET:
                yield next_labels, partial_ratio
            return

        prime, divisor = candidates[index]
        yield from select(index + 1, available_product, new_primes, partial_ratio)
        if available_product % divisor == 0:
            yield from select(index + 1, available_product // divisor,
                              new_primes + [prime], partial_ratio * Fraction(prime + 1, prime))

    yield from select(0, prod(labels), [], ratio)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--use-assigned-exclusion", action="store_true",
                        help="Use the assignment’s additional assumption that 5503 does not divide n.")
    excluded = REQUIRED | ({5503} if parser.parse_args().use_assigned_exclusion else set())
    initial_ratio = prod(Fraction(prime + 1, prime) for prime in REQUIRED)
    states = [((3, 3, 3, 367), initial_ratio)]
    for level in range(2, 71):
        states = [extension for labels, ratio in states
                  for extension in extensions(level, labels, ratio, excluded)]
        print(f"through {2**(level + 1) - 1}: {len(states)} surviving", flush=True)
        if not states:
            return
    raise AssertionError("The certificate left unresolved states.")


if __name__ == "__main__":
    main()
