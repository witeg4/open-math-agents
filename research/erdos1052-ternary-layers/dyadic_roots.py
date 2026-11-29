"""Search Proth-shaped divisors of 3^(2^k)+1 and small successor obstructions."""
from collections import Counter,deque
from functools import lru_cache
from math import isqrt
from pathlib import Path
import argparse,json
from check_census import primes_upto


def search(height, width, small, first=1):
    primes=primes_upto(small)
    @lru_cache(maxsize=None)
    def known(n):
        v=n+1; fs={}
        for p in primes:
            if p*p>v:
                if v>=5:fs[v]=1
                break
            if v%p==0:
                t=0
                while v%p==0:v//=p;t+=1
                if p>=5:fs[p]=t
        return fs
    roots={};facts={}
    for k in range(first,height+1):
        j=1<<k
        found=[]
        # A hit has order 2^(k+1). Each prime divisor must be 1 modulo
        # 2^(k+1), so a candidate below (2^(k+1)+1)^2 must be prime.
        # Even multipliers can occur, e.g. at j=8 and q=193.
        last=min(width,2*j)
        valid=bytearray([1])*(last+1)
        for p in primes:
            if p==2:continue
            # Ignore multiples equal to p itself.
            u=(-pow(2*j,-1,p))%p
            if 2*j*u+1==p:u+=p
            if u<=last:valid[u::p]=bytes(1+(last-u)//p)
        for u in range(1,last+1):
            if valid[u]:
                q=2*j*u+1
                if pow(3,j,q)==q-1:found.append(q)
        roots[k]=found
        parents={r:0 for r in found}; queue=deque(found)
        def path(r):
            a=[]
            while r:
                a.append(r);r=parents[r]
            return a[::-1]
        while queue and k not in facts:
            r=queue.popleft()
            for p,a in known(r).items():
                if a>=2:
                    facts[k]=dict(kind='shift-square',q=p,path=path(r))
                    break
                if p in parents:
                    facts[k]=dict(kind='collision',q=p,left=path(parents[p]),right=path(r))
                    break
                parents[p]=r;queue.append(p)
    return dict(first=first,height=height,width=width,small=small,roots=roots,facts=facts)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('out',type=Path)
    p.add_argument('--first',type=int,default=1)
    p.add_argument('--height',type=int,default=160)
    p.add_argument('--width',type=int,default=20000)
    p.add_argument('--small',type=int,default=10000)
    a=p.parse_args();data=search(a.height,a.width,a.small,a.first)
    a.out.write_text(json.dumps(data,separators=(',',':'))+'\n')
    print('Roots in',sum(bool(v) for v in data['roots'].values()),'heights')
    print('Excluded entire valuation classes',sorted(data['facts']))
