"""Check exact Kummer block splitting against independent integer and Legendre calculations."""
from fractions import Fraction
from math import comb, factorial, isqrt, prod

def valuation(value, p):
    assert value > 0
    answer = 0
    while value % p == 0:
        value //= p
        answer += 1
    return answer

def factorial_value(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total

def central(n, p):
    return factorial_value(2*n,p)-2*factorial_value(n,p)

def split(k, p, t, u, r):
    modulus = p**t
    assert 0 <= r < modulus and k < modulus and u >= 1
    if r > k:
        demand = factorial_value(r,p)-factorial_value(r-k-1,p)
    else:
        demand = t+valuation(u,p)+factorial_value(r,p)+factorial_value(k-r,p)
    incoming = int(2*r >= modulus)
    supply = central(r,p)+central(u,p)+incoming*valuation(2*u+1,p)
    return demand,supply

def check():
    rows = boundaries = rescued = 0
    example = None
    for p in (2,3,5,7,11,13):
        for t in range(1,5):
            modulus = p**t
            for u in range(1,20):
                for r in sorted(set(range(min(modulus,32))) | {modulus//2, (modulus+1)//2, modulus-1}):
                    if r >= modulus:
                        continue
                    n = modulus*u+r
                    for k in range(min(modulus,12)):
                        d,s = split(k,p,t,u,r)
                        assert d == factorial_value(n,p)-factorial_value(n-k-1,p)
                        assert s == central(n,p)
                        if n <= 90:
                            assert d == valuation(prod(range(n-k,n+1)),p)
                            assert s == valuation(comb(2*n,n),p)
                        rows += 1
                        boundaries += int(2*r >= modulus)
                        if central(r,p)+central(u,p) < d <= s:
                            rescued += 1
                            if example is None or n < example[0]:
                                example = n,k,p,t,u,r,d,s
    print(rows,'cases;',boundaries,'incoming carry;',rescued,'needed boundary correction;',example)

if __name__ == '__main__':
    check()
