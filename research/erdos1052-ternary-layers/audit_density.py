"""Independent exact CRT count for the published lower density, over common denominators."""
import argparse,json,gzip
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt,prod
from pathlib import Path

@lru_cache(None)
def factor(n):
    f={};p=2
    while p*p<=n:
        while n%p==0:
            n//=p;f[p]=f.get(p,0)+1
        p+=1
    if n>1:f[n]=f.get(n,0)+1
    return f

def mass(jobs):
    if 1 in jobs:return Fraction(1)
    small=(3,5,7,11,13,17,19,23)
    rules=[];remaining={}
    for n in jobs:
        fs=factor(n);tail=[(p,e) for p,e in fs.items() if p not in small]
        if len(tail)>1:continue
        v=tuple(fs.get(p,0) for p in small)
        p,e=tail[0] if tail else (1,1)
        remaining[p]=max(remaining.get(p,1),p**e)
        rules.append((v,p,p**e))
    if not rules:return Fraction(0)
    caps=[max(rule[0][i] for rule in rules) for i in range(len(small))]
    denominator=prod(remaining.values())
    common=prod(p**e for p,e in zip(small,caps))*denominator
    small_cases=product(*(range(e+1) for e in caps))
    grouped={}
    for v,p,pow_ in rules:grouped.setdefault(v,[]).append((p,pow_))
    total=0
    for vs in small_cases:
        repeats=prod((p-1)*p**(hi-e-1) if e<hi else 1 for p,e,hi in zip(small,vs,caps))
        use={}
        for needs,items in grouped.items():
            if any(a>b for a,b in zip(needs,vs)):continue
            for p,power in items:use[p]=min(use.get(p,power),power)
        excluded=denominator-prod(z-1 for z in use.values())*(denominator//prod(use.values()))
        total+=repeats*excluded
    return Fraction(total,common)

def main(file):
    data=json.loads(gzip.decompress(file.read_bytes()) if file.suffix=='.gz' else file.read_bytes());groups={}
    for key in data['facts']:
        j=int(key);k=(j&-j).bit_length()-1
        groups.setdefault(k,[]).append(j//(2**k))
    share=sum(mass(vals)/(2**(k+1)) for k,vals in groups.items())
    floor=share.numerator*10**15//share.denominator
    print('Exact CRT fraction rounded downward in units of 10^-15:',floor)
    print('Its denominator has',share.denominator.bit_length(),'bits.')
    return floor

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('file',type=Path)
    main(p.parse_args().file)
