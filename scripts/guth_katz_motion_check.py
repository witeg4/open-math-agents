"""Exact cross-check of the motion-line accounting on square grids and a sparse configuration."""
from collections import defaultdict
from math import gcd

def motion(a,b,c,d):
    u,v = b[0]-a[0], b[1]-a[1]
    s,t = d[0]-c[0], d[1]-c[1]
    if v != t:
        num,den = -(u+s), v-t
    else:
        num,den = v+t, u-s
    if den<0: num,den = -num,-den
    g=gcd(num,den)
    num,den=num//g,den//g
    def horizontal(p,q):
        return ((p[0]+q[0])*den+num*(p[1]-q[1]),(p[1]+q[1])*den+num*(q[0]-p[0]))
    xy=horizontal(a,c)
    assert xy==horizontal(b,d)
    return (num,den,*xy)

def verify(A):
    grouped=defaultdict(list)
    for a in A:
        for b in A:
            if a!=b:
                u,v=b[0]-a[0],b[1]-a[1]
                grouped[u*u+v*v].append((a,b,u,v))
    by_motion=defaultdict(set)
    counts=[0,0,0]
    for pairs in grouped.values():
        for a,b,u,v in pairs:
            for c,d,s,t in pairs:
                if (u,v)==(s,t):
                    counts[0]+=1
                    continue
                x=motion(a,b,c,d)
                assert (x[0]==0)==((u,v)==(-s,-t))
                counts[1 if not x[0] else 2]+=1
                by_motion[x].update(((a,c),(b,d)))
    reconstructed=[0,0,0]
    for x,lines in by_motion.items():
        r=len(lines)
        assert len({p for p,q in lines})==r<=len(A)
        reconstructed[1 if not x[0] else 2]+=r*(r-1)
    assert counts[1:]==reconstructed[1:]
    print(len(A), len(grouped), len(by_motion), *counts)

if __name__=='__main__':
    print('points distances motion-points translations half-turns other-rotations')
    for k in range(2,8):
        verify([(i,j) for i in range(k) for j in range(k)])
    verify([(0,0),(1,3),(-2,4),(4,1),(0,5),(3,-3),(1,-1),(5,1),(-2,-4)])
