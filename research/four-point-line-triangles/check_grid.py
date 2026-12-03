"""Check every subset of the 4-by-4 integer grid with at least five points."""
from itertools import combinations
from fractions import Fraction
from math import gcd


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def lines_on_grid():
    lines = {}
    for i, j in combinations(range(16), 2):
        x,y = divmod(i, 4)
        u,v = divmod(j, 4)
        a,b = v-y, x-u
        g = gcd(a,b)
        a,b = a//g,b//g
        if a<0 or (a==0 and b<0):
            a,b = -a,-b
        key = (a,b,a*x+b*y)
        lines[key] = lines.get(key, 0) | (1<<i) | (1<<j)
    return list(lines.values())


def main():
    lines = lines_on_grid()
    tested = 0
    max_ratio = Fraction(0)
    for points in range(1<<16):
        n = points.bit_count()
        if n<5:
            continue
        rich, ordinary = [], 0
        for line in lines:
            part = points & line
            if part.bit_count()==4:
                rich.append(part)
            elif part.bit_count()==2:
                ordinary += 1
        assert ordinary >= len(rich)+3
        neighbors = [0]*16
        for block in rich:
            for i in indices(block):
                neighbors[i] |= block ^ (1<<i)
        m = 6*len(rich)
        triangle_inc = squares = 0
        for i in indices(points):
            inside = neighbors[i]
            d = inside.bit_count()
            within_twice = sum((neighbors[j] & inside).bit_count() for j in indices(inside))
            assert within_twice % 2 == 0
            within = within_twice//2
            cut = sum((neighbors[j] & ~inside).bit_count() for j in indices(inside))
            outside = m-within-cut
            assert 7*within <= 3*d*(d-1)+cut+3*outside+6
            triangle_inc += within
            squares += d*d
        assert triangle_inc % 3 == 0
        triangles = triangle_inc//3
        assert squares <= n*m+3*triangles
        assert 15*triangles <= (4*n-6)*m+6*n
        assert 35*triangles < 4*n**3
        max_ratio = max(max_ratio,Fraction(triangles,n**3))
        tested += 1
    print(tested, 'configurations; maximum triangles/n^3 =', max_ratio)


if __name__ == '__main__':
    main()
