"""Certify target counts from a fixed repeated odd prime power using exact trial division."""
import argparse
from collections import Counter
from functools import lru_cache
from math import isqrt
from binary_capacity import capacity

def trial_primes(limit):
    sieve=bytearray([1])*(limit+1)
    for q in range(2,isqrt(limit)+1):
        if sieve[q]:
            sieve[q*q::q]=bytes(len(sieve[q*q::q]))
    return [q for q in range(2,limit+1) if sieve[q]]

def run(limit):
    primes=trial_primes(isqrt(limit+1)+1)
    @lru_cache(maxsize=None)
    def factors(n):
        values=[]
        for q in primes:
            if q*q>n:break
            while n%q==0:
                values.append(q);n//=q
        if n>1:values.append(n)
        return values
    children={}
    def descend(t):
        if t in children:return
        children[t]=factors(t+1)
        for q,e in Counter(children[t]).items():
            if q>=7 and e==1:descend(q)
    for b in primes:
        if b==2:continue
        e=2;v=b*b
        while v<=limit:
            initial=factors(v+1)
            for q,k in Counter(initial).items():
                if q>=7 and k==1:descend(q)
            bound=capacity(initial,children,b)
            yield b,e,v,initial,children,bound
            e+=1;v*=b

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit',type=int)
    args=parser.parse_args()
    counts=Counter();first={}
    for b,e,v,roots,children,bound in run(args.limit):
        counts[bound]+=1
        first[bound]=min(first.get(bound,v),v)
    print('Prime powers',sum(counts.values()),'largest target count',max(counts))
    for k in sorted(counts):print(k,counts[k],first[k])
