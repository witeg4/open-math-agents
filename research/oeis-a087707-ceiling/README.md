# First returns for the 5/3 ceiling map

For a positive integer n, repeatedly apply f(x)=(5/3)ceil(x). [OEIS A087707](https://oeis.org/A087707) asks if an integer larger than n always occurs. Lagarias and Sloane study the broader class of approximate multiplication maps. [Paper](https://arxiv.org/abs/math/0309389)

Put g(x)=ceil(5x/3) on natural numbers. The (j+1)-st rational iterate is (5/3)g^j(n), so its denominator is one precisely when 3 divides g^j(n). Since the orbit of positive n under g is strictly increasing, any positive-time integral rational iterate exceeds n.

## Exhaustive intervals

| Inclusive upper endpoint | Largest first-return time | Least start attaining it |
| ---: | ---: | ---: |
| 100,000 | 29 | 42,013 |
| 282,429,536,481 = 3²⁴ | 71 | 19,684,709,423 |
| 68,630,377,364,883 = 3²⁹ | 81 | 61,144,259,590,120 |
| 1,853,020,188,851,841 = 3³² | 84 | 1,659,680,381,073,458 |

The largest times at depths 29 and 32 each occurred once. At depth 32 the two-block program used lengths 16 and 16 and checked 4,294,967,296 surviving orbits individually. An independent depth-32 ternary search verified the same distribution. Every count and least starter agrees across the two methods after step 32. The earlier counts agree with the exact congruence formula. The CSV files report counts and least starters. No finite computation decides the general conjecture.

The forward program appends ternary digits to the initial state. After d steps, changing the starting integer by 3^d times q changes the current integer by 5^d times q. If the current residue is zero, one arithmetic progression of starts can be counted at once. At the chosen cutoff every remaining starter is finished individually. Direct rational arithmetic verifies all counts and least starters up to 100,000.

An independent program tests blocks of lengths 14 and 15 separately. To join a first-block pair (r,u) to a second-block pair (s,v), choose the unique 0≤q<3¹⁵ satisfying u+5¹⁴q ≡ s mod 3¹⁵. The start is r+3¹⁴q. Its state after 29 iterations is v+5¹⁵ floor((u+5¹⁴q)/3¹⁵). This accounts for exactly 2²⁹ continuations. The two programs agree in every bucket after step 29, including the least starter in each bucket. At steps j≤29 the exact counts are 2^(j−1)3^(29−j).

Compile scan.cpp and meet.cpp with a C++17 compiler and optimization. Run the following in this directory.

```sh
c++ -O3 -std=c++17 scan.cpp -o scan
c++ -O3 -std=c++17 meet.cpp -o meet
./scan 100000 8 > test.csv
python3 verify_small.py
./scan 68630377364883 27 > depth29.csv
./meet 14 15 > meet29.csv
./scan 1853020188851841 32 > depth32.csv
./meet 16 16 > meet32.csv
python3 test_meet.py
```

## Two runs at once

At an integer x with residue c in {1,2}, write y=2x+c. While 3 divides y, one g step changes y to 5y/3 with the same offset c. Write S(y)=5^v(y/3^v), where v is the 3-adic valuation of y. This strips an entire run of equal residues in one operation.

For x≡2 mod 3 start from y=2x+2. The end of the first run changes the offset by −1. The end of the next changes the offset by +1. The resulting map is F(y)=S(S(y)−1)+1. If the original orbit avoids zero mod 3 forever, each F-iterate remains divisible by 3. Conversely, while each F-iterate remains divisible by 3, these runs cover the original orbit with no gaps.

For the assigned case x≡8 mod 9, the scaled initial states are the positive multiples of 18. The open arithmetic question is whether the F-orbit of every such multiple eventually leaves the multiples of 3.

## How long two orbits agree

Two starting states x<y have identical residues mod 3 along the first L iterates if and only if 3^L divides y−x. Thus their longest common initial word has length exactly v₃(y−x). For any survivor whose first J+L residues are nonzero, all J+1 length-L binary words starting at positions 0 to J are distinct when 5^J(n+1)≤3^(J+L). Indeed, 3^J(g^J(n)+1)≤5^J(n+1), so the positive differences of the relevant starting states are all below 3^L.

In a direct test of one million positive starts congruent to 2 modulo 3, summing the lengths of completed runs reproduced every original return time. The record 71-step trajectory from 19,684,709,423 used 19 accelerated rounds.

## The assigned residue class

For positive n≡8 modulo 9, the exact first-return search now covers n≤3³⁴=16,677,181,699,666,569. It enumerated all 4,294,967,296 depth-34 survivors in this class. The unique longest orbit starts at 2,650,403,116,541,123 and first reaches an integer at step 91. Its 18 accelerated rounds are recorded in record91.json. The integer reached is 408,835,075,645,920,565,228,516,731,323,372,395. The file class8-depth34.json gives the full tail distribution.

To replay this class, compile segments.cpp as segments alongside sweep.py, then run `python3 sweep.py 17,17,8`. Each completed block is checkpointed.

## Where an infinite compressed orbit would have to live

For every y>1 the map F fixes y exactly when y≡2 mod 3. Whenever y is a positive multiple of 3, S(y)>y. On a surviving two-run transition between positive even multiples of 3, F(y)≡6 mod 30. The second run has positive length on such a transition, so it supplies a factor 5 to F(y)−1.

The transitions inside this progression are injective. Define D(z)=3^w(z/5^w) for w=v₅(z). For positive y divisible by 3 and coprime to 5, the exact inverse is D(D(F(y)−1)+1)=y. First undo the second stripping at F(y)−1, using 5∤S(y)−1. Then undo the first at S(y), using 5∤y. Thus two distinct starting states congruent to 6 modulo 30 can never have the same immediate successor. Fixed.lean, Inverse.lean and Core.lean formalize these claims.

Census.lean proves the exact finite count in arbitrary depth L. The residue itinerary gives a bijection from the 3^L initial residue classes to all length-L words over {0,1,2}. Restricting to words with no zero leaves exactly 2^L classes. Record.lean verifies the 91-step example against the original rational recurrence and proves that no earlier positive-time iterate has denominator one.
