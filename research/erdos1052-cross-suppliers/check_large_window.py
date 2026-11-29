"""Enumerate every potential exceptional Fermat prime in a bounded interval.

The prime-divisor theorem gives z = 1 mod 2^(t+2) for t >= 2. Sieve each
progression by small primes, then check the defining Fermat congruence exactly.
"""
from math import isqrt
import sys
LOW=54525953
EXCLUDED={25,30,36,77}
def small_primes(limit):
    a=bytearray([1])*(limit+1)
    for p in range(2,isqrt(limit)+1):
        if a[p]:a[p*p::p]=bytes((limit-p*p)//p+1)
    return [p for p in range(5,limit+1) if a[p]]
def run(bits):
    cap=1<<bits; primes=small_primes(32768);found=[]
    for t in range(20,bits-2):
        if t in EXCLUDED:continue
        step=1<<(t+2);k=(LOW-2+step)//step
        while (1+k*step)%3!=2:k+=1
        first=1+k*step;stride=3*step
        count=max(0,(cap-1-first)//stride+1)
        masks=[(p,(-first*pow(stride,-1,p))%p) for p in primes]
        for start in range(0,count,1<<20):
            n=min(count-start,1<<20);mask=bytearray([1])*n
            for p,offset in masks:
                j=(offset-start)%p
                if j<n:mask[j::p]=bytes((n-1-j)//p+1)
            for j,ok in enumerate(mask):
                if not ok:continue
                z=first+(start+j)*stride
                if pow(2,1<<t,z)==z-1:found.append((t,z));print(t,z,flush=True)
    return found
if __name__=='__main__':
    bits=int(sys.argv[1]) if len(sys.argv)>1 else 50
    assert bits in (50,53,56)
    actual=run(bits)
    expected=[(21,4485296422913),(23,167772161),(26,76861124116481)]
    if bits>=53:expected.extend([(29,2405286912458753),(38,2917004348489729)])
    assert actual==expected
    print(f'Complete through 2^{bits} for all permitted Fermat indices.')
