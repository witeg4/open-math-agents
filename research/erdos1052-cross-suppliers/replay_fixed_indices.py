"""Recheck the fixed residue-two Fermat factors and every allowed cross divisor."""
from pathlib import Path
from functools import lru_cache
from math import prod,isqrt
import gzip,json
r=Path(__file__).resolve().parent
def main(filename="fixed-index-full.json.gz"):
    data=json.loads(gzip.decompress((r/filename).read_bytes()))
    ws=set(json.loads((r/'remaining-at-53.json').read_text()))
    for group in json.loads((r/'chain-at-56.json').read_text()).values():
        for w,_ in group:ws.remove(w)
    assert len(ws)==217
    small={3,5,7,19,31,223,607};known={3:5,5:19,7:223,19:607}
    @lru_cache(None)
    def prime(p):
        if str(p) not in data['primes']:
            assert p<=20000000
            return p>=2 and all(p%q for q in range(2,isqrt(p)+1))
        rec=data['primes'][str(p)]
        if rec[0]=='proth':
            _,k,n,a=rec
            return k>0 and n>0 and k<2**n and p==k*2**n+1 and pow(a,(p-1)//2,p)==p-1
        tag,a,f=rec
        return tag=='lucas' and p>2 and prod(q**e for q,e in f)==p-1 and pow(a,p-1,p)==1 and all(q<p and e>=1 and prime(q) and pow(a,(p-1)//q,p)!=1 for q,e in f)
    @lru_cache(None)
    def abundance(w,h,states,chain):
        from even_abundance import run
        answer=run(w,2**h,states,7,True,2,24) if chain else run(w,2**h,states,6,True,binary_floor=512 if h==138 else 128)
        assert answer['visited']==states and not answer['cutoff'] and not answer['visit limit'], (w,h,states,chain,answer)
    for text,(z,rows) in sorted(data['indices'].items(),key=lambda x:int(x[0])):
        t=int(text)
        assert prime(z) and z>24989 and z%3==2 and pow(2,1<<t,z)==z-1
        assert set(map(int,rows))==ws
        for sw,row in rows.items():
            w=int(sw);assert prime(w)
            order=w-1
            residual=w-1
            factors=[]
            for p in range(2,isqrt(w-1)+1):
                if residual%p==0:
                    factors.append(p)
                    while residual%p==0:residual//=p
            if residual>1:factors.append(residual)
            for p in factors:
                while order%p==0 and pow(z,order//p,w)==1:order//=p
            assert all(order%p!=0 or pow(z,order//p,w)!=1 for p in factors)
            assert pow(z,order,w)==1
            kind=row[0]
            if kind in ('abundance','chain'):
                _,h,states=row
                assert z>=2**h and h>=56
                abundance(w,h,states,kind=='chain')
                continue
            if kind=='order':
                assert order%4!=0
                continue
            if kind=='paired':
                _,j=row
                assert order==2*j and j%2==0 and w%3==2 and pow(z,j,w)==w-1
                assert pow(z,j,w*w)!=w*w-1
                continue
            _,j,q,path,*rest=row
            assert 2*j==order and j%2==0 and prime(q) and q not in (2,w,z)
            def divisible(v,d):return pow(z,j,d)==d-1 if v==z else (v+1)%d==0
            def follow(path):
                v=z
                for x in path:
                    assert x>=2100 and x not in (w,z) and prime(x) and divisible(v,x)
                    v=x
                assert divisible(v,q)
                return v
            v=follow(path)
            if kind=='forbidden':assert q<2100 and q not in small
            elif kind=='square':assert divisible(v,q*q)
            else:
                assert kind=='shared'
                other=rest[0]
                if other and other[0]=='known':
                    u=known[q];assert other[1]==u and (u+1)%q==0
                else:u=follow(other)
                assert v!=u
        print(f'Index {t} excluded for all {len(ws)} bases.')
if __name__=='__main__':
    import sys
    main(*sys.argv[1:])
