"""Verify the pair census by propagating exponent bitsets down the prime graph."""
from array import array
from functools import lru_cache
from math import isqrt
import argparse

def run(maximum, limit):
    spf=array('I',range(limit+2))
    for k in range(2,isqrt(limit+1)+1):
        if spf[k]!=k:continue
        for n in range(k*k,limit+2,k):
            if spf[n]==n:spf[n]=k
    primes=[k for k in range(5,limit+1) if spf[k]==k]
    def factors(n):
        f=[]
        while n>1:
            k=spf[n];f.append(k)
            while n%k==0:n//=k
        return f

    @lru_cache(None)
    def multiples(d):
        mask=0
        for v in range(d,maximum+1,2*d):mask|=1<<v
        return mask

    def flood(base):
        roots={};bad=0
        for p in primes:
            order=p-1
            for k in reversed(factors(order)):
                while order%k==0 and pow(base,order//k,p)==1:order//=k
            assert pow(base,order,p)==1 and all(pow(base,order//k,p)!=1 for k in factors(order))
            if order%2:continue
            d=order//2
            if d>maximum:continue
            assert pow(base,d,p)==p-1
            roots[p]=multiples(d)
            for v in range(d,maximum+1,2*d):
                if pow(base,v,p*p)==p*p-1:bad|=1<<v
        reach=roots.copy()
        for p in reversed(primes):
            through=reach.get(p,0)
            if not through:continue
            for q in factors(p+1):
                if q<5:continue
                if (p+1)%(q*q)==0:bad|=through
                other=reach.get(q,0)
                bad|=other&through
                reach[q]=other|through
        return roots,reach,((1<<(maximum+1))-2)&~bad

    aroot,abin,apass=flood(2)
    eroot,eter,epass=flood(3)
    def pairs(binary,ternary):
        rows=[0]*(maximum+1)
        for q in binary.keys()&ternary.keys():
            new=ternary[q]&epass;xs=binary[q]&apass
            if not new:continue
            while xs:
                b=xs&-xs;xs-=b
                rows[b.bit_length()-1]|=new
        return sum(bin(row).count('1') for row in rows)
    a=bin(apass).count('1');e=bin(epass).count('1')
    mixed=pairs(abin,eter); direct=pairs(aroot,eroot)
    print('Separate survivors',a,e,'pairs',a*e,'mixed',mixed,'direct',direct,'remaining',a*e-mixed)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--maximum',type=int,default=10000)
    p.add_argument('--limit',type=int,default=1000000)
    args=p.parse_args();run(args.maximum,args.limit)
