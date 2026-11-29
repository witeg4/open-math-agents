"""Verify all cross-divisor order and prime-path obstructions at the three small Fermat roots."""
from pathlib import Path
from functools import lru_cache
from math import isqrt
from collections import Counter
import gzip,json
from verify_fermat_window import shifted_obstruction
r=Path(__file__).resolve().parent
known={3,5,7,19,31,223,607};suppliers={3:5,5:19,7:223,19:607}
@lru_cache(None)
def prime(p):
    if p in (14073749003304961,7036874501652481):
        shifted_obstruction();return True
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
def factors(n):
    return [p for p in range(2,n+1) if n%p==0 and prime(p)]
def first_order(z,w):
    n=w-1
    for p in factors(w-1):
        while n%p==0 and pow(z,n//p,w)==1:n//=p
    assert pow(z,n,w)==1 and all(pow(z,n//q,w)!=1 for q in factors(n))
    return n
def verify(data=None):
    ws=[w for w in range(2626,24990) if w%4==1 and prime(w)]
    assert len(ws)==1185
    if data is None:
        data=json.loads(gzip.decompress((r/'cross-window-orders.json.gz').read_bytes()))
    for z in map(int,data):
        tally=Counter();rows=data[str(z)]
        for w in ws:
            ordw=first_order(z,w)
            if ordw%4:
                assert str(w) not in rows
                tally['order']+=1;continue
            c=rows[str(w)];j=c[-1]
            if c[0]=='abundance':
                from even_abundance import run
                assert 2*j==ordw
                if (z,w,j)==(76861124116481,19777,3296):
                    assert z>2**46
                    result=run(w,2**46)
                else:
                    assert (z,w,j)==(2405286912458753,18433,9216) and z>2**50
                    result=run(w,2**50,lookahead=6)
                assert not (result['cutoff'] or result['visit limit'])
                tally['abundance']+=1;continue
            kind,q,path=c[:3]
            assert 2*j==ordw and j%2==0 and pow(z,j,w)==w-1
            e=j
            if kind=='lift-forbidden':
                assert w%3==2 and z%3==2 and pow(z,j,w*w)!=w*w-1
                e*=w
            assert prime(q) and q>2 and q not in (z,w)
            def hit(p,d):return pow(z,e,d)==d-1 if p==z else (p+1)%d==0
            def follow(xs):
                p=z
                for x in xs:
                    assert prime(x) and x>=2100 and x not in (w,z) and hit(p,x)
                    p=x
                assert hit(p,q)
                return p
            a=follow(path)
            if kind in ('forbidden','lift-forbidden'):assert q<2100 and q not in known
            elif kind=='square':assert hit(a,q*q)
            else:
                assert kind=='shared'
                if c[3]=='known':b=suppliers[q];assert (b+1)%q==0
                else:b=follow(c[3])
                assert a!=b or hit(a,q*q)
            tally['path']+=1
        print(z,dict(tally),'all',len(ws),'possible cross divisors excluded')
if __name__=='__main__':verify()
