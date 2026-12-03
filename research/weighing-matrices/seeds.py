"""Find skew Goethals-Seidel arrays and check their complete Gram matrices."""

from itertools import combinations_with_replacement, product
from functools import lru_cache


def profile(row):
    n = len(row)
    return tuple(sum(x * row[(i + shift) % n] for i, x in enumerate(row))
                 for shift in range(n // 2 + 1))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def matrix(rows):
    a, b, c, d = rows
    n = len(a)
    blocks = [
        [(a, 1, 0), (b, 1, 1), (c, 1, 1), (d, 1, 1)],
        [(b, -1, 1), (a, 1, 0), (d, -1, 2), (c, 1, 2)],
        [(c, -1, 1), (d, 1, 2), (a, 1, 0), (b, -1, 2)],
        [(d, -1, 1), (c, -1, 2), (b, 1, 2), (a, 1, 0)],
    ]

    def entry(i, j):
        r, s, mode = blocks[i // n][j // n]
        index = (j - i, -i - j, i + j)[mode]
        return s * r[index % n]
    return [[entry(i, j) for j in range(4*n)] for i in range(4*n)]


def verify(mat, weight):
    n = len(mat)
    assert all(len(row) == n for row in mat)
    for i, x in enumerate(mat):
        for j, y in enumerate(mat):
            assert x[j] in (-1, 0, 1)
            assert x[j] == -y[i]
            assert sum(a*b for a, b in zip(x, y)) == weight * (i == j)


@lru_cache(None)
def seeds(n):
    generic = {}
    skew = {}
    for row in product((-1, 0, 1), repeat=n):
        p = profile(row)
        generic.setdefault(p, row)
        if all(x == -row[-i % n] for i, x in enumerate(row)):
            skew.setdefault(p, row)
    pairs = {}
    for a, b in combinations_with_replacement(generic, 2):
        pairs.setdefault(add(a, b), (generic[a], generic[b]))
    found = {}
    for w in range(4*n):
        for a, b in product(skew, generic):
            s = add(a, b)
            needed = (w-s[0],) + tuple(-x for x in s[1:])
            if needed in pairs:
                rows = (skew[a], generic[b], *pairs[needed])
                verify(matrix(rows), w)
                found[w] = rows
                break
    return found


if __name__ == '__main__':
    for n in (1, 3, 5, 6, 7):
        print(f'order {4*n}:', sorted(seeds(n)))
