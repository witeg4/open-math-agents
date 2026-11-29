"""Exact finite optimization over prime-power precisions for the k=16 small-prime tests."""
from fractions import Fraction
from count_classes import levels

def allocate(cap):
    primes=(2,3,5,7,11,13)
    best={0:(Fraction(1),())}
    for p in primes:
        options=[]
        for t,good in enumerate(levels(16,p,cap)):
            if t==0:continue
            modulus=p**t
            bits=(modulus-1).bit_length()
            if bits>cap:break
            ratio=Fraction(good,modulus)
            if ratio>0:
                options.append((bits,ratio,t))
        nxt={}
        for used,(value,precisions) in best.items():
            for bits,ratio,t in options:
                cost=used+bits
                if cost>cap:break
                score=value*ratio
                if cost not in nxt or nxt[cost][0]<score:
                    nxt[cost]=(score,precisions+(t,))
        best=nxt
    for limit in [128,192,256,320,384,448,512]:
        candidates=[(score,used,ts) for used,(score,ts) in best.items() if used<=limit]
        if not candidates:continue
        value,bits,ts=max(candidates)
        print('budget',limit,'used',bits,'precisions',ts,'certified',f'{float(value):.12f}',flush=True)

if __name__=='__main__':
    allocate(512)
