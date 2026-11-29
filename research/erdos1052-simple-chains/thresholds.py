"""Independently certify the first possible simple root for one to five marked primes."""
from math import isqrt, prod


def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))


def first_possible(m, ceiling):
    minimum = prod([7,11,13,17,19][:m])
    # A productive internal simple vertex other than the root multiplies the
    # product requirement by at least 13/7. The root contributes a factor of 2.
    assert (ceiling+1)*7 < 26*minimum
    # A root with m direct distinct targets must have t+1 divisible by 2D.
    # In this interval the multiple of 2D is necessarily exactly one.
    assert ceiling+1 < 4*minimum
    products = []

    def visit(lower, remaining, value):
        if remaining==0:
            t=2*value-1
            if prime(t):
                products.append(t)
            return
        q=lower
        while 2*value*q**remaining<=ceiling+1:
            if prime(q):
                visit(q+2,remaining-1,value*q)
            q+=2

    visit(7,m,1)
    assert products and min(products)==ceiling
    return min(products)


if __name__=="__main__":
    for m,t in enumerate((13,181,2617,34033,874873),1):
        print(m,first_possible(m,t))
