"""Independently verify every even-exponent exclusion from divisibility and Lucas witnesses."""
from pathlib import Path
from math import gcd,isqrt,prod
from functools import lru_cache
import json,gzip
r=Path(__file__).resolve().parent
known={3,5,7,19,31,223,607};suppliers={3:5,5:19,7:223,19:607}
def run():
    bank=json.loads(gzip.decompress((r/'prime-certificates.json.gz').read_bytes()))
    @lru_cache(None)
    def ordinary(p):
        info=bank[str(p)]
        if info is None:
            return 2<=p<1000 and all(p%q for q in range(2,isqrt(p)+1))
        a,items=info
        return (1<a<p and all(q<p and ordinary(q) and e>=1 for q,e in items)
                and prod(q**e for q,e in items)==p-1 and pow(a,p-1,p)==1
                and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in items))
    all_w={w for w in range(2100,24990) if all(w%q for q in range(2,isqrt(w)+1))}
    for h in (1,2):
        records=json.loads((r/f'even-{h}.json').read_text())
        assert set(map(int,records))==all_w
        largest=0
        for ws,c in records.items():
            w=int(ws);typ,q=c[:2]
            assert ordinary(w) and ordinary(q) and q>=3 and q!=w
            def simple(x):
                return x!=w and (x<54525953 or x%3!=2)
            def term(p):return 1+(w**(2**h) if p==w else p)
            def reach(path):
                nonlocal largest
                donor=w
                for p in path:
                    assert ordinary(p) and p>=2100 and simple(p) and term(donor)%p==0
                    donor=p;largest=max(largest,p)
                assert term(donor)%q==0
                return donor
            if typ=='two-roots':
                other=c[2]
                assert ordinary(other) and q!=other
                assert min(q,other)>=54525953 and q%3==other%3==2
                assert term(w)%q==term(w)%other==0
                continue
            first=reach(c[2])
            if typ=='forbidden':
                assert q<2100 and q not in known
            else:
                assert typ=='square' and simple(q)
                if c[3]=='known':
                    donor=suppliers[q]
                    assert donor!=first and (donor+1)%q==0
                else:
                    second=reach(c[3])
                    assert second!=first or term(first)%(q*q)==0
        print('Verified',len(records),'odd-multiple exclusions at index',2**h,
              'largest certified intermediate prime',largest,flush=True)
if __name__=='__main__':run()
