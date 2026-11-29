"""Replay a full layer of mixed-power prime paths using only exact integer arithmetic."""
import gzip,json,sys
from math import isqrt,gcd,prod
from pathlib import Path
from functools import lru_cache
r=Path(__file__).resolve().parent
def load(name):return json.loads(gzip.decompress((r/name).read_bytes()))
def verify(h):
    records=load(f'higher-{h}-records.json.gz')
    bank=load('prime-certificates.json.gz');bank.update(load(f'higher-{h}-primes.json.gz'))
    @lru_cache(None)
    def prime(n):
        b=bank[str(n)]
        if b is None:return 2<=n<1000 and all(n%i for i in range(2,isqrt(n)+1))
        a,fs=b
        return (1<a<n and all(q<n and e>0 and prime(q) for q,e in fs)
                and prod(q**e for q,e in fs)==n-1 and pow(a,n-1,n)==1
                and all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q,e in fs))
    ws={w for w in range(2100,24990) if all(w%q for q in range(2,isqrt(w)+1))}
    assert set(map(int,records))<=ws
    for key,c in records.items():
        w=int(key);typ,q=c[:2]
        assert prime(w) and prime(q) and q>=3 and q!=w
        def ordinary(x):return x!=w and (x<54525953 or x%3!=2 or (x-1)%2**21!=0)
        def hits(p,x):
            return pow(w,1<<h,x)==x-1 if p==w else (p+1)%x==0
        def follow(path):
            donor=w
            for p in path:
                assert prime(p) and p>=2100 and ordinary(p) and hits(donor,p)
                donor=p
            assert hits(donor,q)
            return donor
        first=follow(c[2])
        if typ=='forbidden':
            assert q<2100 and q not in {3,5,7,19,31,223,607}
        elif typ=='square':
            assert ordinary(q) and hits(first,q*q)
        else:
            assert typ=='collision' and ordinary(q)
            if c[3]=='known':
                second={3:5,5:19,7:223,19:607}[q]
                assert second!=first and (second+1)%q==0
            else:
                second=follow(c[3])
                assert first!=second or hits(first,q*q)
    print('Verified',len(records),'of',len(ws),'candidate primes excluded at valuation',h,
          'using',prime.cache_info().currsize,'checked primes.')
    return len(records)
if __name__=='__main__':verify(int(sys.argv[1]))
