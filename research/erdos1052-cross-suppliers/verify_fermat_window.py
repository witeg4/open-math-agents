"""Check every possible prime z below 2^42, without a primality oracle."""
from math import gcd
CAP=2**42
LOW=54525953
def window():
    answer=[]
    # For t>=20, a prime divisor z of F_t is 1 modulo 2^(t+2),
    # and z=2 modulo 3 makes (z-1)/2^22 equal to 1 modulo 3.
    for z in range(1+2**22,CAP,3*2**22):
        if z<LOW:continue
        k=(z-1)//2**22
        top=20+(k&-k).bit_length()-1
        v=pow(2,2**20,z)
        for t in range(20,top+1):
            if v==z-1:answer.append((t,z))
            v=v*v%z
    assert answer==[(23,167772161),(36,2748779069441)]
    return [(t,z) for t,z in answer if t not in {25,30,36,77}]
def prime(p,a,fs):
    from math import prod
    assert prod(q**e for q,e in fs)==p-1 and pow(a,p-1,p)==1
    assert all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in fs)
def shifted_obstruction():
    small=(2,3,5,7,19,73,911)
    from math import isqrt
    for p in small:assert all(p%i for i in range(2,isqrt(p)+1))
    vals=[(291271,15,[(2,1),(3,1),(5,1),(7,1),(19,1),(73,1)]),
          (3495253,2,[(2,2),(3,1),(291271,1)]),(13981013,2,[(2,2),(3495253,1)]),
          (27962027,2,[(2,1),(13981013,1)]),
          (14073749003304961,14,[(2,25),(3,1),(5,1),(27962027,1)]),
          (7036874501652481,7,[(2,24),(3,1),(5,1),(27962027,1)])]
    passed=set(small)
    for p,a,fs in vals:
        assert all(q in passed for q,e in fs);prime(p,a,fs);passed.add(p)
    z=167772161;q=14073749003304961;r=7036874501652481
    assert (z*z+1)%q==0 and (q+1)%r==0 and (r+1)%911==0
    assert q>24989 and r>24989 and q!=z and r!=z
    return z,q,r,911
if __name__=='__main__':
    print('Fermat candidates',window())
    print('Contradiction for an exponent equal to twice an odd number',shifted_obstruction())
