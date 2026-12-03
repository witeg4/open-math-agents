"""Independent replay of the finite prime product using a GCD for each candidate."""
from math import gcd, isqrt, prod


def replay():
    limit = 100_000_000
    # Slot i represents the odd integer 2i+1.
    odd = bytearray([1])*(limit//2)
    odd[0] = 0
    for p in range(3,isqrt(limit)+1,2):
        if odd[p//2]:
            start = p*p//2
            odd[start::p] = bytes((len(odd)-1-start)//p+1)
    forbidden = prod(q for q in range(3,5001,2) if odd[q//2] and
                     pow(2,(q-1)//2,q) == q-1)
    upper = 10**16
    count = 0
    for block in range(0,limit+1,24):
        for r in (5,23):
            p = block+r
            if p>limit or not odd[p//2] or gcd(p*p+p+1,forbidden)!=1:
                continue
            quotient, remainder = divmod(upper*p,p-1)
            upper = quotient + (remainder != 0)
            count += 1
    assert (count,upper)==(661669,16041632390189199)
    print('Independent prime, quadratic character, and gcd replay:',count,upper)


if __name__ == '__main__':
    replay()
