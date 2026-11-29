"""Measure binary–ternary path collisions after each seed separately passes its own tests."""
from collections import defaultdict, deque
from functools import lru_cache
import argparse
from check_census import distinct_factors, primes_upto

def root_lists(base, maximum, primes):
    roots=[[] for _ in range(maximum+1)]
    for p in primes:
        if p<5:continue
        order=p-1
        for r in distinct_factors(order,primes):
            while order%r==0 and pow(base,order//r,p)==1:
                order//=r
        if order%2:continue
        j=order//2
        if j>maximum:continue
        assert pow(base,j,p)==p-1
        for n in range(j,maximum+1,2*j):
            roots[n].append(p)
    return roots

def build(base, maximum, primes, factors):
    roots=root_lists(base,maximum,primes)
    surviving={}
    for n in range(1,maximum+1):
        if any(pow(base,n,p*p)==p*p-1 for p in roots[n]):continue
        parents={p:0 for p in roots[n]}
        queue=deque(roots[n])
        failed=False
        while queue and not failed:
            p=queue.popleft()
            for q in factors(p):
                if q in parents or (p+1)%(q*q)==0:
                    failed=True
                    break
                parents[q]=p
                queue.append(q)
        if not failed:surviving[n]=parents
    return surviving

def chain(parents,q):
    result=[]
    while q:
        result.append(q)
        q=parents[q]
    return list(reversed(result))

def run(maximum,limit):
    primes=primes_upto(limit)
    @lru_cache(None)
    def factors(p):return tuple(q for q in distinct_factors(p+1,primes) if q>=5)
    binary=build(2,maximum,primes,factors)
    ternary=build(3,maximum,primes,factors)
    masks=defaultdict(int)
    for a,parents in binary.items():
        for q in parents:masks[q]|=1<<a
    bad=direct=0;example=None
    root_masks=defaultdict(int)
    for a,parents in binary.items():
        for q,p in parents.items():
            if not p:root_masks[q]|=1<<a
    for e,parents in ternary.items():
        totals=roots=0
        for q,p in parents.items():
            totals|=masks[q]
            if not p:roots|=root_masks[q]
        assert roots&~totals==0
        bad+=bin(totals).count("1")
        direct+=bin(roots).count("1")
        if example is None and e>800:
            other=totals&~roots
            while other:
                one=other&-other;a=one.bit_length()-1
                other-=one
                if a<=800:continue
                meet=max(set(binary[a])&set(parents))
                left=chain(binary[a],meet);right=chain(parents,meet)
                if len(left)>=2 and len(right)>=2:
                    example=(a,e,left,right);break
    # Cross-check the bit count by direct set intersection on a small subgrid.
    for e in range(1,min(201,maximum+1)):
        if e not in ternary:continue
        mask=0
        for q in ternary[e]:mask|=masks[q]
        for a in range(1,min(201,maximum+1)):
            if a in binary:assert bool(mask>>a&1)==bool(binary[a].keys()&ternary[e].keys())
    product=len(binary)*len(ternary)
    print('Finite grid',maximum,'root prime limit',limit)
    print('Binary exponents passing separately',len(binary),'ternary',len(ternary))
    print('Pairs passing separately',product,'mixed exclusions',bad,'including direct seed collisions',direct)
    print('Additional exclusions using successor paths',bad-direct,'pairs surviving all tests',product-bad)
    print('Two nontrivial paths meeting',example)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--maximum',type=int,default=10000)
    p.add_argument('--limit',type=int,default=1000000)
    args=p.parse_args();run(args.maximum,args.limit)
