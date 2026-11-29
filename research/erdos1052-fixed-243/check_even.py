"""Exclude every even binary exponent at least 128 when the odd core is 3^5."""
from functools import lru_cache
from math import prod

from audit import possible_prime

FORCED = (31, 61)
BINARY = 2**128


@lru_cache(maxsize=200000)
def possible_root(root):
    if root < 5 or root % 4 != 1 or not possible_prime(root):
        return False
    odd_part = root - 1
    while odd_part % 2 == 0:
        odd_part //= 2
    # A prime dividing 2^a+1 for even a has order divisible by four.
    return pow(2, 2 * odd_part, root) != 1


@lru_cache(maxsize=30000)
def eligible_divisors(labels, upper):
    """All products of submultisets of labels through the required upper bound."""
    divisors = {1}
    for label in labels:
        divisors.update(d * label for d in tuple(divisors) if d <= upper // label)
    return sorted(divisors)


def represented_roots(labels, low, high):
    for cost in eligible_divisors(labels, high // 6):
        root = 6 * cost - 1
        if low <= root < high and possible_root(root):
            yield root, cost


@lru_cache(maxsize=30000)
def weights(low, labels, used):
    # For an unassigned root 6h-1, h either divides the available labels
    # or has a factor among the remaining primes, all at least low.
    least_root = max(5, 6 * low - 1)
    if not used:
        for root, _ in represented_roots(labels, low, least_root):
            least_root = root
            break
    m = len(labels)
    left = 122 * (BINARY + 1) * (low + 1)**m * low
    right = 243 * BINARY * (low - 1)**m * (low - 2)
    if not used:
        left *= least_root + 1
        right *= least_root
    return left, right


def transition(low, labels, numerator, denominator, used):
    high = 2 * low
    candidates = []
    for divisor in eligible_divisors(labels, low):
        b = max(1, (low // divisor).bit_length())
        p = (divisor << b) - 1
        if low <= p < high and p not in FORCED and possible_prime(p):
            candidates.append((p, divisor))

    def finish(available, added, num, den, assigned):
        if 122 * num >= 243 * den:
            return
        remaining = list(added)
        for p in labels:
            if available % p == 0:
                available //= p
                remaining.append(p)
        if available != 1:
            return
        next_labels = tuple(sorted(remaining))
        up, down = weights(high, next_labels, assigned)
        if num * up >= den * down:
            yield next_labels, num, den, assigned

    def choose(index, available, added, num, den):
        if 122 * num >= 243 * den:
            return
        if index == len(candidates):
            yield from finish(available, added, num, den, used)
            if not used:
                for root, cost in represented_roots(labels, low, high):
                    if root not in added and available % cost == 0:
                        yield from finish(available // cost, added, num * (root + 1), den * root, True)
            return
        p, cost = candidates[index]
        yield from choose(index + 1, available, added, num, den)
        if available % cost == 0:
            yield from choose(index + 1, available // cost, (*added, p), num * (p + 1), den * p)

    yield from choose(0, prod(labels), (), numerator, denominator)


def verify(last=105):
    states = [((3, 3, 3, 3), prod(p + 1 for p in FORCED), prod(FORCED), False)]
    visited = 0
    for level in range(2, last):
        visited += len(states)
        states = [child for state in states for child in transition(2**level, *state)]
        print('cutoff', 2**(level + 1) - 1, 'surviving', len(states), flush=True)
        if not states:
            print('Exhausted', visited, 'states.', flush=True)
            return
    raise RuntimeError(f'{len(states)} unresolved states remain at the last cutoff.')


if __name__ == '__main__':
    verify()
