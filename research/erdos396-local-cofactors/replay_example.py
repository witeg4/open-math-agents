"""Independently replay a finite descending-window witness using exact local tests."""
import json,sys
from math import isqrt, prod
from collections import Counter
from pathlib import Path
from check_blocks import central,split,valuation

def prime(q):
    return q>=2 and all(q%d for d in range(2,isqrt(q)+1))

def replay(path):
    data=json.loads(Path(path).read_text())
    k,n=data['k'],data['n']
    assert 0<=k<n and len(data['offsets'])==k+1
    need=Counter()
    details={}
    for i,raw in enumerate(data['offsets']):
        fs={int(p):e for p,e in raw.items()}
        assert all(type(e) is int and e>0 and prime(p) for p,e in fs.items())
        assert prod(p**e for p,e in fs.items())==n-i
        need.update(fs)
        for p,e in fs.items():
            if p<=k:continue
            u=(n-i)//p**e
            assert p not in details and u%p!=0 and 0<=i<p
            available=central(u,p)+int(p<=2*i)
            assert e<=available,(p,u,e,available)
            details[p]=(i,e,u,available)
    for p in need:
        if p<=k:
            t=0
            while p**t<=k:t+=1
            u,r=divmod(n,p**t)
            demand,supply=split(k,p,t,u,r)
            assert demand==need[p] and supply>=demand
        assert central(n,p)>=need[p]
    print('k=',k,'n=',n,'distinct primes=',len(need),'large-prime tests=',len(details),'largest prime=',max(need))
    print('Offset credits:',[(p,i,e,u,paid) for p,(i,e,u,paid) in sorted(details.items()) if p<=2*i])

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    replay(sys.argv[1])
