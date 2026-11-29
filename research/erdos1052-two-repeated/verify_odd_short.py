"""Replay obstructions for every prime divisor of an odd exponent below 37."""
from pathlib import Path
from math import gcd,prod,isqrt
from functools import lru_cache
import json
r=Path(__file__).resolve().parent
data=json.loads((r/'odd-short.json').read_text())
@lru_cache(None)
def prime(p):
    c=data['primes'][str(p)]
    if c is None:return 2<=p<1000 and all(p%d for d in range(2,isqrt(p)+1))
    a,fs=c
    return (1<a<p and prod(q**e for q,e in fs)==p-1 and pow(a,p-1,p)==1 and
            all(q<p and e>0 and prime(q) and gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in fs))
rows=data['records'];ws={3967,7933,8191,16381,19423};known={3,5,7,19,31,223,607}
ps={j for j in range(3,37,2) if all(j%d for d in range(2,isqrt(j)+1))}
assert set(map(int,rows))==ws
for w in ws:
    assert set(map(int,rows[str(w)]))==ps
    for j in ps:
        c=rows[str(w)][str(j)];kind,q,path=c[:3];assert prime(q)
        def ordinary(p):return p!=w and (p<54525953 or p%3!=2 or (p-1)%2**21!=0)
        def follow(path):
            p=w
            for x in path:
                assert prime(x) and x>=2100 and ordinary(x)
                assert ((w**j+1) if p==w else (p+1))%x==0
                p=x
            return p,((w**j+1) if p==w else p+1)
        p,v=follow(path);assert v%q==0
        if kind=='forbidden':assert 2<q<2100 and q not in known
        elif kind=='square':assert q>2 and ordinary(q) and v%(q*q)==0
        else:
            assert kind=='collision' and ordinary(q)
            if c[3]=='known':p2={3:5,5:19,7:223,19:607}[q];v2=p2+1
            else:p2,v2=follow(c[3])
            assert v2%q==0 and (p!=p2 or v%(q*q)==0)
assert all(any(e%j==0 and e//j%2 for j in ps) for e in range(3,37,2))
print(len(ws)*len(ps),'verified seed obstructions. Every odd exponent must be at least 37.')
