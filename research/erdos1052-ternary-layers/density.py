"""A lower natural-density bound for the union of verified odd-multiple classes."""
from itertools import product
from math import prod
import argparse,json,gzip
from pathlib import Path
from check_census import primes_upto

SCALE=10**15
SMALL=(3,5,7,11,13,17,19,23)

def density(gens,primes,small):
    if 1 in gens:return SCALE
    if not gens:return 0
    maxima=[0]*len(small);terms=[]
    for m in gens:
        exps=[]
        for i,p in enumerate(small):
            a=0
            while m%p==0:m//=p;a+=1
            maxima[i]=max(maxima[i],a);exps.append(a)
        if m==1:
            terms.append((tuple(exps),1,1));continue
        # Retain the cases with at most one prime outside the conditioning set.
        for p in primes:
            if m%p==0:break
            if p*p>m:p=m;break
        old=m
        while m%p==0:m//=p
        if m==1:terms.append((tuple(exps),p,old))
    by_pattern={}
    for exps,p,power in terms:
        bucket=by_pattern.setdefault(exps,{})
        bucket[p]=min(bucket.get(p,power),power)
    baseline=0
    for vals in product(*(range(mx+1) for mx in maxima)):
        num=1;den=1
        allowed={}
        for p,x,mx in zip(small,vals,maxima):
            if x==mx:den*=p**x
            else:num*=p-1;den*=p**(x+1)
        for exp,targets in by_pattern.items():
            if all(e<=v for e,v in zip(exp,vals)):
                for p,power in targets.items():
                    allowed[p]=min(allowed.get(p,power),power)
        # Given the small-prime valuation bin, the other prime-power
        # divisibilities are independent by CRT. Round the surviving
        # fraction upwards, then the excluded mass downwards.
        survive=SCALE
        for power in allowed.values():
            survive=(survive*(power-1)+power-1)//power
        baseline+=num*(SCALE-survive)//den
    return baseline

def lower_bound(gens,condition=8):
    primes=primes_upto(max(gens))
    by_height={}
    for j in gens:
        k=(j&-j).bit_length()-1
        by_height.setdefault(k,[]).append(j>>k)
    total=0
    for k,parts in sorted(by_height.items()):
        local=density(parts,primes,SMALL[:condition])
        total+=local//(1<<(k+1))
        print(k,local)
    print('Certified lower bound:',total,'/',SCALE)
    return total

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file',type=Path)
    p.add_argument('--condition',type=int,choices=range(9),default=8)
    a=p.parse_args()
    lower_bound([int(j) for j in json.loads(gzip.decompress(a.file.read_bytes()) if a.file.suffix=='.gz' else a.file.read_bytes())['facts']],a.condition)
