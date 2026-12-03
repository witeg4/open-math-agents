"""Extend the finite prime sieve using rigorous periodic counts beyond the cutoff."""
from array import array
from bisect import bisect_right
from math import prod


def make_wheel():
    primes = (5, 7, 11, 13, 19, 37)
    period = 24 * prod(primes)
    allowed = bytearray(period)
    for r in (5, 23):
        allowed[r::24] = bytes([1])*(period//24)
    for q in primes:
        for r in range(q):
            if r == 0 or (q%8 in (3, 5) and (r*r+r+1)%q == 0):
                allowed[r::q] = bytes(period//q)
    residues = array('I')
    start = allowed.find(1)
    while start != -1:
        residues.append(start)
        start = allowed.find(1,start+1)
    return period,residues


def extrapolate(cutoff, upper, scale, wheel):
    period, residues = wheel

    def count(x):
        blocks, remainder = divmod(x,period)
        return blocks*len(residues) + bisect_right(residues,remainder)

    best = (0,0,0)
    left = cutoff
    while 100*upper < 199*scale:
        bound = left - (100*upper*left + 199*scale-1)//(199*scale)
        if bound > best[0]:
            best = (bound,left,upper)
        right = left + max(1,left//100)
        hits = count(right)-count(left)
        # Each reciprocal Euler factor here is at most 1/(1-1/(left+1)).
        # Bernoulli bounds their product by (left+1)/(left+1-hits).
        denom = left+1-hits
        assert denom > 0
        upper = (upper*(left+1)+denom-1)//denom
        left = right
    bound, endpoint, numerator = best
    assert 100*numerator*endpoint <= 199*scale*(endpoint-bound)
    print('period',period,'residues',len(residues),'extension endpoint',endpoint,
          'upper numerator',numerator,'maximum excluded factor count',bound)
    return best
