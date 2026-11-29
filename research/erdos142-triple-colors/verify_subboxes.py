"""Check the K=1 subset certificate for triple-rich subsets of mixed radix-19 boxes."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path
import json
from verify_radix19 import free, signed, subsets

def fits(small, big):
    return any(all(value <= big[offset+i] for i,value in enumerate(small))
               for offset in range(len(big)-len(small)+1))

@lru_cache(None)
def convolution(a,b):
    result=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            result[i+j]+=x*y
    return tuple(result)

@lru_cache(None)
def product(polynomials):
    return convolution(product(polynomials[:-1]),polynomials[-1]) if polynomials else (1,)

@lru_cache(None)
def maximum_ratio(capacities):
    # Between breakpoints (s+nm)^3/m^2 has no internal maximum.
    histogram=Counter(capacities)
    allocated=0
    larger=len(capacities)
    maximum=Fraction(0)
    for m,n in sorted(histogram.items()):
        if m:
            maximum=max(maximum,Fraction((allocated+m*larger)**3,m*m))
        allocated+=m*n
        larger-=n
    return maximum

def main():
    rows=json.loads((Path(__file__).parent/'digit-heights.json').read_text())
    expected={d for d in subsets(tuple(range(10))) if d and free(d,4)}
    assert len(rows)==len(expected)==667 and {tuple(row['digits']) for row in rows}==expected
    types=set()
    for row in rows:
        d=tuple(row['digits'])
        assert len(d) == len(row['height'])
        f=dict(zip(d,row['height']))
        assert min(f.values())==0 and max(f.values())<=3
        assert all(f[x]+f[2*y-x]>2*f[y] for x in d for y in d if x<y and 2*y-x in f)
        assert signed(d)<=24 and len(d)<=8
        if len(d)>1:
            h=d[-1]-d[0]
            assert signed(d)<=2*(2*h-1)
            poly=tuple(row['height'].count(i) for i in range(1+max(f.values())))
            types.add((h,poly))
    polynomials={poly for _,poly in types}
    maximal=sorted(p for p in polynomials if not any(p!=q and fits(p,q) for q in polynomials))
    assert maximal==[(2,3,2),(3,3,1),(4,3,0,1),(5,2)]
    assert 2*24**6 < 10*19**6
    for j in range(8,13):
        maximum=Fraction(0)
        for seq in combinations_with_replacement(maximal,j-1):
            base=product(seq)
            for h,top in types:
                maximum=max(maximum,2*maximum_ratio(convolution(base,top))/((2*h-1)*19**(j-1)))
        assert maximum<1
        print(j,maximum,float(maximum))
    assert 38*8**13*40**2 < 19**13 and 8*43**2 < 19*40**2
    print('Dimensions 1–7 have fewer than 10N triples. Dimensions 8 and above meet K=1.')

if __name__=='__main__':
    main()
