"""Verify every reported dyadic root and successor certificate, including large roots."""
from math import isqrt
from pathlib import Path
import argparse,json
from verify_sieve import hit,ordinary


def verify(data):
    for ks,roots in data['roots'].items():
        k=int(ks); j=1<<k
        assert data.get('first',1)<=k<=data['height']
        for q in roots:
            assert q%2==1 and 3<q<(2*j+1)**2 and hit(j,q)
            # For each prime s|q, 3^j=-1 (mod s). Since j=2^k and
            # s is odd, its order is exactly 2j, so s>=2j+1.
            # A composite q must have a prime divisor <=sqrt(q).
    for ks,c in data['facts'].items():
        j=1<<int(ks);q=c['q'];roots=data['roots'][ks]
        assert q<10**9 and ordinary(q)
        def path(a):
            if not a:
                assert hit(j,q)
                return 0
            assert a[0] in roots
            for v,w in zip(a,a[1:]):
                assert 5<=w<10**9 and ordinary(w) and (v+1)%w==0
            assert (a[-1]+1)%q==0
            return a[-1]
        if c['kind']=='shift-square':
            r=path(c['path']);assert r and (r+1)%(q*q)==0
        else:
            assert c['kind']=='collision' and path(c['left'])!=path(c['right'])
    return {int(k) for k in data['facts']}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('files',type=Path,nargs='+')
    a=p.parse_args()
    heights=set()
    for source in a.files:heights.update(verify(json.loads(source.read_text())))
    print('Verified',len(heights),'entire dyadic valuation classes:',sorted(heights))
