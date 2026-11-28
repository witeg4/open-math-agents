"""Compare actual translation orbits of primitive necklaces with k-central counts."""
from itertools import product
from math import comb, factorial, prod

def rotations(word):
    return (word[i:] + word[:i] for i in range(len(word)))

def primitive_necklaces(k, d):
    result = set()
    for word in product(range(k*k), repeat=d):
        orbit = set(rotations(word))
        if len(orbit) == d and min(orbit) == word:
            result.add(word)
    return result

def decoration_count(k, d):
    necklaces = primitive_necklaces(k, d)
    remaining = set(necklaces)
    colors = 0
    while remaining:
        word = next(iter(remaining))
        orbit = set()
        for a, b in product(range(k), repeat=2):
            shifted = tuple(((v//k+a)%k)*k+(v%k+b)%k for v in word)
            orbit.add(min(rotations(shifted)))
        h = k*k//len(orbit)
        assert k%h == 0 and len(orbit) == k*(k//h)
        colors += k//h
        remaining.difference_update(orbit)
    assert len(necklaces) == k*colors
    return colors

def partitions(colors, n):
    counts = [1]+[0]*n
    for size, choices in enumerate(colors, 1):
        for _ in range(choices):
            for w in range(size, n+1):
                counts[w] += counts[w-size]
    return counts

for k, n in ((1,8),(2,6),(3,5),(4,4),(5,3)):
    colors=[decoration_count(k,j) for j in range(1,n+1)]
    counts=partitions(colors,n)
    expected=[k**j*prod(1+k*i for i in range(j))//factorial(j) for j in range(n+1)]
    assert counts==expected
    print('k',k,'part colors',colors,'partition counts',counts,flush=True)

for k in range(1,26):
    n=35
    rooted=[0]*(n+1)
    colors=[]
    for j in range(1,n+1):
        rooted[j]=(k*k)**j-sum(rooted[i] for i in range(1,j) if j%i==0)
        assert rooted[j]%(k*j)==0
        colors.append(rooted[j]//(k*j))
    a=[1]+[0]*n
    for j,q in enumerate(colors,1):
        old=a
        a=[sum(old[s-r*j]*(comb(q+r-1,r) if r and q else int(r==0)) for r in range(s//j+1)) for s in range(n+1)]
    for j in range(n+1):
        assert factorial(j)*a[j]==k**j*prod(1+k*i for i in range(j))
print('Euler products verified through n=35 for k=1 through 25.')
