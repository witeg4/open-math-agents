"""Verify PARI ECPP chains with affine arithmetic and a supplied terminal primality test."""
from math import gcd, isqrt


def check_chain(n, rows, prime):
    for value, trace, scale, coefficient, coordinates in rows:
        assert value == n and n >= 5 and n % 2
        order = n + 1 - trace
        assert trace*trace < 4*n and scale > 0 and order % scale == 0
        successor = order // scale
        # A slightly stronger integral bound than (fourth_root(n)+1)^2.
        assert (isqrt(isqrt(n)) + 2)**2 < successor < n
        x, y = coordinates
        intercept = (y*y - x*x*x - coefficient*x) % n
        assert gcd(4*coefficient**3 + 27*intercept**2, n) == 1

        def add(left, right):
            if left is None:
                return right
            if right is None:
                return left
            x1, y1 = left
            x2, y2 = right
            if x1 == x2:
                if (y1 + y2) % n == 0:
                    return None
                assert y1 == y2
                numerator = 3*x1*x1 + coefficient
                denominator = 2*y1
            else:
                numerator = y2-y1
                denominator = x2-x1
            # Inverting only units makes every operation valid modulo every prime divisor of n.
            slope = numerator * pow(denominator, -1, n) % n
            x3 = (slope*slope-x1-x2) % n
            return x3, (slope*(x1-x3)-y1) % n

        def multiple(k, point):
            total = None
            while k:
                if k % 2:
                    total = add(total, point)
                k //= 2
                if k:
                    point = add(point, point)
            return total

        point = multiple(scale, (x % n, y % n))
        assert point is not None and multiple(successor, point) is None
        n = successor
    return prime(n)
