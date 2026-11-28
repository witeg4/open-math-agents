"""Exact arithmetic check of the four-prime Fourier gap in BSKK, section 3.1.

For a uniform box of length n, the normalized Fourier multiplier at t is
n^{-1} sum_{j<n} zeta^(tj), where zeta = exp(2*pi*i/210).
The normalized row is the sum of the multiplier norms over t=k*r+l*q,
divided by sqrt(q), for q*r=210 and q>1. We verify all lengths 35..69.
Every larger box splits into a length-35 box and a translate of a shorter
eligible box. The triangle inequality extends the same bound to every n>=35.
"""
from fractions import Fraction as F
from math import cos, factorial, isqrt, pi, sin

MODULUS = 210
SCALE = 100_000_000


def arctan_bounds(reciprocal, terms=16):
    """Alternating series bounds for arctan(1/reciprocal)."""
    def partial(length):
        return sum((F((-1)**j, (2*j+1) * reciprocal**(2*j+1)) for j in range(length)), F(0))
    a, b = partial(terms), partial(terms + 1)
    return min(a, b), max(a, b)


def certify_first_root():
    a0, a1 = arctan_bounds(5)
    b0, b1 = arctan_bounds(239)
    # Machin's formula for pi; the next arctangent term bounds the truncation error.
    lower, upper = 16*a0 - 4*b1, 16*a1 - 4*b0
    angle = F(2_991_993, SCALE)
    angle_error = max(abs(angle - lower/105), abs(angle - upper/105))
    # The derivative of exp(ix) has modulus one. Bound the Taylor tail at angle
    # by summing absolute values, with successive ratios at most angle/6.
    taylor_error = angle**5 / factorial(5) / (1 - angle/6)
    x = 1-angle**2/2+angle**4/24
    y = angle-angle**3/6
    nearest = (99_955_243, 2_991_547)
    approximation_error = abs(x-F(nearest[0], SCALE)) + abs(y-F(nearest[1], SCALE))
    assert angle_error + taylor_error + approximation_error <= F(1, 25_000_000)
    return nearest


def certified_roots():
    a, b = certify_first_root()
    # Trigonometry proposes certificate entries. The acceptance tests below
    # use integers and prove their accuracy independently of floating point.
    roots = [(round(SCALE*cos(2*pi*t/MODULUS)), round(SCALE*sin(2*pi*t/MODULUS)))
             for t in range(MODULUS)]
    assert roots[0] == (SCALE, 0)
    assert all(abs(x) <= SCALE and abs(y) <= SCALE for x, y in roots)
    for (x, y), (u, v) in zip(roots, roots[1:]):
        assert abs(SCALE*u - (a*x-b*y)) <= 2*SCALE
        assert abs(SCALE*v - (a*y+b*x)) <= 2*SCALE
    # Each approximate point has norm <=2. Each rotation adds at most
    # 2/25000000 from the first-root error and 4/SCALE from coordinate error.
    assert 209*(2*F(1,25_000_000)+F(4,SCALE)) <= F(1,20_000)
    return roots


def check():
    roots = certified_roots()
    partial = [(0,0)] * MODULUS
    largest_squared, largest_row = F(0), None
    for n in range(1,70):
        partial = [(x+roots[((n-1)*t)%MODULUS][0], y+roots[((n-1)*t)%MODULUS][1])
                   for t, (x,y) in enumerate(partial)]
        if n < 34:
            continue
        floors = [isqrt(x*x+y*y)//10_000 for x, y in partial]
        if n == 34:
            # Charge n/20000 per Fourier sum for the root approximation.
            numerator = 2*sum(floors)-MODULUS*n
            assert numerator > 0 and (100*numerator)**2 > (103*20_000*n)**2*MODULUS
            continue
        ceilings = [v+1 for v in floors]
        for q in range(2,MODULUS+1):
            if MODULUS % q:
                continue
            r = MODULUS//q
            for offset in range(r):
                total = sum(ceilings[(k*r+offset*q)%MODULUS] for k in range(q))
                numerator = 2*total + q*n
                upper_squared = F(numerator**2, (20_000*n)**2*q)
                assert upper_squared <= F(993,1000)**2
                if upper_squared > largest_squared:
                    largest_squared, largest_row = upper_squared, (n,q,offset)
    print('Upper bound 993/1000 for all n >= 35. Lower bound 103/100 for the full row at n = 34.')
    print('Largest squared upper certificate:', largest_squared, 'at (n,q,offset) =', largest_row)


if __name__ == '__main__':
    check()
