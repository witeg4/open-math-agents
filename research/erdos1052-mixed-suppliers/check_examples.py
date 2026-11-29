"""Check the path theorem on known unitary perfect numbers and the two local boundaries."""
from itertools import combinations
from math import prod, isqrt


def prime(n):
    return n >= 2 and all(n % p for p in range(2,isqrt(n)+1))


def check(n, factors):
    assert all(prime(p) and e >= 1 for p,e in factors.items())
    assert prod(p**e for p,e in factors.items()) == n
    assert prod(1+p**e for p,e in factors.items()) == 2*n
    donors = {p for p,e in factors.items() if p == 2 or e == 1}
    repeated = {q for q,e in factors.items() if q != 2 and e >= 2
                and any(pow(p,factors[p],q) == q-1 for p in donors)}
    arrows = {q:{s for s in factors if s != 2 and pow(q,factors[q],s) == s-1}
              for q in repeated}
    for k in range(1,len(repeated)+1):
        for row in combinations(repeated,k):
            subset = set(row)
            assert any(arrows[q]-subset for q in row)
            values = [1+q**factors[q] for q in row]
            odd_product = prod(v//(v & -v) for v in values)
            left = prod(q**(factors[q]-1) for q in row)
            assert left % odd_product != 0
    print(n, {q:sorted(out) for q,out in arrows.items()})


if __name__ == '__main__':
    check(6,{2:1,3:1})
    check(60,{2:2,3:1,5:1})
    check(90,{2:1,3:2,5:1})
    check(87360,{2:6,3:1,5:1,7:1,13:1})
    check(146361946186458562560000,
          {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1})
    assert 90 == 2*3**2*5 and 5+1 == 2*3 and 3**2+1 == 2*5
    assert prime(67) and prime(937) and 938 == 7*2*67 and 67**4+1 == 937*21506
