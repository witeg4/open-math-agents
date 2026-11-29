"""Certificates for forbidden odd multiples of ternary exponents in the single-repeat case."""
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations
from math import isqrt
import argparse, json
from pathlib import Path
from check_census import distinct_factors, primes_upto


def enumerate_roots(maximum, prime_limit, primes):
    by_hit = defaultdict(list)
    for q in primes:
        if q < 5 or q > prime_limit:
            continue
        order = q-1
        for l in distinct_factors(q-1, primes):
            while order%l==0 and pow(3,order//l,q)==1:
                order //= l
        if order%2==0 and order//2 <= maximum:
            by_hit[order//2].append(q)
    return by_hit


def obstruction(j, roots, primes, factors):
    # A source is the ternary seed (0) or a unique ordinary successor.
    # Once discovered, each ordinary prime supplies its successor only once.
    parent = {q:0 for q in roots}
    stack = deque(roots)
    def path(p):
        trace=[]
        while p:
            trace.append(p)
            p=parent[p]
        return trace[::-1]
    for q in roots:
        if pow(3,j,q*q)==q*q-1:
            return dict(kind='seed-square',q=q)
    while stack:
        r=stack.popleft()
        for q,v in factors(r):
            if v>=2:
                return dict(kind='shift-square',q=q,path=path(r))
            if q in parent:
                return dict(kind='collision',q=q,left=path(parent[q]),right=path(r))
            parent[q]=r
            stack.append(q)
    return None


def run(maximum,prime_limit):
    primes=primes_upto(prime_limit)
    by_hit=enumerate_roots(maximum,prime_limit,primes)
    @lru_cache(maxsize=None)
    def factors(r):
        n=r+1;out=[]
        for q in distinct_factors(n,primes):
            if q>=5:
                power=0
                while n%q==0:
                    n//=q;power+=1
                out.append((q,power))
        return tuple(out)
    seed=[[] for _ in range(maximum+1)]
    for d,qs in by_hit.items():
        for j in range(d,maximum+1,2*d):
            seed[j].extend(qs)
    eliminated=bytearray(maximum+1)
    facts={}
    for j in range(1,maximum+1):
        if eliminated[j]:
            continue
        found=obstruction(j,sorted(seed[j]),primes,factors)
        if found:
            facts[str(j)]=found
            for m in range(j,maximum+1,2*j):
                eliminated[m]=1
    return dict(maximum=maximum,prime_limit=prime_limit,eliminated=sum(eliminated),facts=facts)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--maximum',type=int,default=100000)
    p.add_argument('--prime-limit',type=int,default=1000000)
    a=p.parse_args()
    data=run(a.maximum,a.prime_limit)
    a.output.write_text(json.dumps(data,separators=(',',':'))+'\n')
    print('Excluded',data['eliminated'],'of',a.maximum,'exponents with',len(data['facts']),'minimal certificates')
    print(Counter(v['kind'] for v in data['facts'].values()))
