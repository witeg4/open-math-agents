"""Build a finite CRT witness for runs of exponents needing many odd powerful components."""
from math import gcd,isqrt
from pathlib import Path
import json

def prime(n):
    return n>=2 and (n==2 or n%2 and all(n%d for d in range(3,isqrt(n)+1,2)))

def build(length,targets):
    binary=1<<length.bit_length()
    base,period=0,binary
    roots=set()
    rows=[]
    for j in range(1,length+1):
        t=(j&-j).bit_length()-1
        B=1<<(t+1 if t<=1 else t+2)
        for l in targets:
            square=l*l
            m=(-2*pow(B,-1,square))%square
            if not m%2:m+=square
            while True:
                q=1+B*m
                if m>1 and q>max(targets) and q not in roots and gcd(m,period)==1 and prime(q) and pow(2,(1<<t)*m,q)==q-1:
                    break
                m+=2*square
            adjustment=(-(base+j)*pow(period,-1,m))%m
            base+=period*adjustment
            period*=m
            roots.add(q)
            rows.append(dict(offset=j,core_prime=l,root=q,odd_period=m))
    return dict(length=length,minimum=len(targets),start=str(base),period=str(period),rows=rows)
if __name__=='__main__':
    root=Path(__file__).parent
    result=build(32,[3,5,7,11,13,17,19,23,29,31])
    (root/'fermat-consecutive-block.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('rows',len(result['rows']),'largest root',max(r['root'] for r in result['rows']),
          'period digits',len(result['period']),'start digits',len(result['start']))
