"""Factor the early dyadic seeds, retaining independently checkable primality trees."""
from collections import Counter,deque
from functools import lru_cache
from math import gcd, isqrt, prod
import json, sys
from pathlib import Path
from check_census import primes_upto
from seed_sieve import obstruction

primes=primes_upto(5000)
def probable(n):
    if n<2:return False
    for p in primes[:20]:
        if n%p==0:return n==p
    t=n-1
    while t%2==0:t//=2
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        b=pow(a,t,n)
        if b in (1,n-1):continue
        e=t
        while e<n-1 and b!=n-1:
            b=b*b%n;e*=2
        if b!=n-1:return False
    return True

def split(n):
    for p in primes:
        if n%p==0:return p
    for c in range(1,18):
        y=2;span=1;g=1
        while span<=262144 and g==1:
            x=y
            for _ in range(span):y=(y*y+c)%n
            for start in range(0,span,64):
                old=y;acc=1
                for _ in range(min(64,span-start)):
                    y=(y*y+c)%n;acc=acc*abs(x-y)%n
                g=gcd(acc,n)
                if g!=1:break
            span*=2
        if g==n:
            for _ in range(65):
                old=(old*old+c)%n;g=gcd(abs(x-old),n)
                if g>1:break
        if 1<g<n:return g
    raise ValueError('factor budget exhausted',n)

@lru_cache(None)
def factors(n):
    if n==1:return ()
    if probable(n):return (n,)
    d=split(n)
    return tuple(sorted(factors(d)+factors(n//d)))

proof={}
def certify(p):
    if p in proof:return
    if p<10**7:
        assert p>=2 and all(p%i for i in range(2,isqrt(p)+1))
        proof[p]=None;return
    fac=Counter(factors(p-1))
    assert prod(q**a for q,a in fac.items())==p-1
    for q in fac:certify(q)
    for a in range(2,10000):
        if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in fac):
            proof[p]=dict(base=a,factors=sorted(fac.items()));return
    raise ValueError('no primality witness',p)

def check(k):
    j=1<<k
    f=factors(3**j+1)
    assert prod(f)==3**j+1
    for p in f:certify(p)
    roots=sorted({p for p in f if p>=5})
    def shifts(r):
        a=factors(r+1)
        assert prod(a)==r+1
        for q in a:certify(q)
        return [(q,e) for q,e in Counter(a).items() if q>=5]
    fact=obstruction(j,roots,[],shifts)
    return dict(roots=roots,proof=fact)

if __name__=='__main__':
    ans={}
    for k in map(int,sys.argv[2:]):
        try:
            ans[k]=check(k)
            print(k,ans[k],flush=True)
        except ValueError as e:print(k,e,flush=True)
        Path(sys.argv[1]).write_text(json.dumps(dict(heights=ans,primes=proof),separators=(',',':'))+'\n')
