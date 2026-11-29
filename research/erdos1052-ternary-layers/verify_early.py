"""Check Lucas primality certificates for early dyadic roots and their prime paths."""
from functools import lru_cache
from math import gcd,isqrt,prod
from pathlib import Path
import argparse,json
from verify_sieve import hit,prove

def verify(file):
    data=json.loads(file.read_text());certs=data['primes']
    @lru_cache(None)
    def prime(n):
        witness=certs[str(n)]
        if witness is None:
            return 2<=n<10**7 and all(n%d for d in range(2,isqrt(n)+1))
        fs=witness['factors'];a=witness['base']
        return (n>2 and 1<a<n and len({p for p,e in fs})==len(fs)
                and all(2<=p<n and e>=1 and prime(p) for p,e in fs)
                and prod(p**e for p,e in fs)==n-1 and pow(a,n-1,n)==1
                and all(gcd(pow(a,(n-1)//p,n)-1,n)==1 for p,e in fs))
    excluded=[]
    for ks,item in data['heights'].items():
        j=1<<int(ks);roots=item['roots']
        assert all(prime(p) and hit(j,p) for p in roots)
        if item['proof']:
            prove(j,item['proof'],lambda n:n>=5 and prime(n));excluded.append(int(ks))
    print('Verified early valuation exclusions:',excluded)
    return excluded

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('file',type=Path)
    verify(p.parse_args().file)
