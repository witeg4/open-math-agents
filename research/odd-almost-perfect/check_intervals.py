"""Recompute the three bounds using a CRT wheel and unrounded rational products."""
from bisect import bisect_right
from fractions import Fraction


def crt_wheel():
    residues, modulus = [5,23], 24
    for prime in (5,7,11,13,19,37):
        acceptable = {r for r in range(1,prime)
                      if prime%8 not in (3,5) or (r*r+r+1)%prime}
        residues = [r + j*modulus for j in range(prime) for r in residues
                    if (r+j*modulus)%prime in acceptable]
        modulus *= prime
    residues.sort()
    assert (modulus,len(residues))==(84444360,2611200)
    return modulus,residues


def main():
    period,residues = crt_wheel()

    def total(through):
        return through//period*len(residues)+bisect_right(residues,through%period)

    cases = [(1,1,38386747444,1156452458), (7,6,270481305,8113292),
             (143,120,136132725,4101535)]
    for numerator,denominator,endpoint,count in cases:
        upper = Fraction(16041632390189199*numerator,10**16*denominator)
        a = 100_000_000
        while a < endpoint:
            b = a + a//100
            h = total(b)-total(a)
            upper *= Fraction(a+1,a+1-h)
            a = b
        assert a==endpoint
        assert upper * Fraction(a,a-count) <= Fraction(199,100)
        print('Exact rational interval and tail check:',endpoint,count)


if __name__ == '__main__':
    main()
