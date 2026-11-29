"""Independently replay the prime paths and count the union of forbidden exponents."""
from collections import Counter
from functools import lru_cache
from math import isqrt
from pathlib import Path
import argparse,json,gzip


@lru_cache(None)
def ordinary(p):
    return type(p) is int and p>=5 and all(p%d for d in range(2,isqrt(p)+1))


def hit(j,q):
    x=1
    for bit in bin(j)[2:]:
        x=(x*x)%q
        if bit=='1':
            x=(3*x)%q
    return x==q-1


def prove(j,c,ordinary_prime=ordinary):
    q=c['q']
    assert ordinary_prime(q)
    if c['kind']=='seed-square':
        assert hit(j,q*q)
        return
    def source(path):
        if not path:
            assert hit(j,q)
            return 0
        assert all(ordinary_prime(p) for p in path) and hit(j,path[0])
        assert all((a+1)%b==0 for a,b in zip(path,path[1:]))
        assert (path[-1]+1)%q==0
        return path[-1]
    if c['kind']=='shift-square':
        r=source(c['path'])
        assert r and (r+1)%(q*q)==0
    else:
        assert c['kind']=='collision'
        assert source(c['left'])!=source(c['right'])


def verify(path):
    d=json.loads(gzip.decompress(path.read_bytes()) if path.suffix==".gz" else path.read_bytes())
    facts={int(j):c for j,c in d['facts'].items()}
    max_j=d['maximum']
    covered=set()
    for j,c in sorted(facts.items()):
        assert 1<=j<=max_j and j not in covered
        prove(j,c)
        covered.update(range(j,max_j+1,2*j))
    assert len(covered)==d['eliminated']
    above=[j for j in facts if j>800]
    print('Verified',len(facts),'primitive exclusions,',len(above),'above 800.')
    print('Union through',max_j,':',len(covered),'excluded;',max_j-len(covered),'unresolved.')
    print('Valuation of index at two across the primitive exclusions:',sorted(Counter((j&-j).bit_length()-1 for j in facts).items()))
    for j in (134,802,808,818):
        if j in facts: print(j,facts[j])
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file',type=Path)
    verify(p.parse_args().file)
