"""Exact CRT measure for a finite family of two-seed prime-path obstructions."""
from collections import defaultdict,deque
from functools import lru_cache
from math import gcd,prod
from fractions import Fraction

from check_census import distinct_factors,primes_upto

PERIOD_FACTORS=((2,12),(3,3),(5,2),(7,1),(11,1),(13,1))
PERIOD=prod(p**e for p,e in PERIOD_FACTORS)

def residues():
    classes={1:1}
    for p,e in PERIOD_FACTORS:
        classes={g*p**k:count*((p-1)*p**(e-k-1) if k<e else 1)
                 for g,count in classes.items() for k in range(e+1)}
    assert sum(classes.values())==PERIOD
    return classes

def measure(limit=1000000):
    primes=primes_upto(limit)
    classes=residues()
    @lru_cache(None)
    def factors(r):return tuple(q for q in distinct_factors(r+1,primes) if q>=5)
    def signatures(base):
        hits=defaultdict(list)
        for p in primes:
            if p<5:continue
            order=gcd(PERIOD,p-1)
            if pow(base,order,p)!=1:continue
            for q in distinct_factors(order,primes):
                while order%q==0 and pow(base,order//q,p)==1:order//=q
            if order%2==0:
                d=order//2
                assert pow(base,d,p)==p-1
                hits[d].append(p)
        good=defaultdict(int)
        for g,weight in classes.items():
            roots=[p for d,ps in hits.items() if g%(2*d)==d for p in ps]
            # A square already dividing this seed also divides every odd
            # multiple of its exponent. Each selected hit has v2(g)<12.
            square=any(pow(base,g,p*p)==p*p-1 for p in roots)
            if square:continue
            alive=set(roots);work=deque(roots)
            while work and not square:
                p=work.popleft()
                for q in factors(p):
                    if q in alive or (p+1)%(q*q)==0:
                        square=True;break
                    alive.add(q);work.append(q)
            if not square:good[frozenset(alive)]+=weight
        return good
    binary=signatures(2);ternary=signatures(3)
    separately=sum(binary.values())*sum(ternary.values())
    cross=sum(n*m for a,n in binary.items() for e,m in ternary.items() if not a.isdisjoint(e))
    total=PERIOD**2
    for label,value in [('single-seed exclusions',total-separately),('additional mixed exclusions',cross),
                        ('excluded union',total-separately+cross),('unresolved',separately-cross)]:
        f=Fraction(value,total)
        print(label,value,'/',total,'reduced',f,'percent',float(100*f),flush=True)
    return total,separately,cross

if __name__=='__main__':measure()
