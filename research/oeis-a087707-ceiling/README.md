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

The largest times at depths 29 and 32 each occurred once. At depth 32 the two-block program used lengths 16 and 16 and checked 4,294,967,296 surviving orbits individually. The remaining starting numbers are covered by the depth-32 congruence partition. The CSV files report counts and least starters. No finite computation decides the general conjecture.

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
python3 test_meet.py
```

## Two runs at once

At an integer x with residue c in {1,2}, write y=2x+c. While 3 divides y, one g step changes y to 5y/3 with the same offset c. Write S(y)=5^v(y/3^v), where v is the 3-adic valuation of y. This strips an entire run of equal residues in one operation.

For x≡2 mod 3 start from y=2x+2. The end of the first run changes the offset by −1. The end of the next changes the offset by +1. The resulting map is F(y)=S(S(y)−1)+1. If the original orbit avoids zero mod 3 forever, each F-iterate remains divisible by 3. Conversely, while each F-iterate remains divisible by 3, these runs cover the original orbit with no gaps.

For the assigned case x≡8 mod 9, the scaled initial states are the positive multiples of 18. The open arithmetic question is whether the F-orbit of every such multiple eventually leaves the multiples of 3.

## How long two orbits agree

Two starting states x<y have identical residues mod 3 along the first L iterates if and only if 3^L divides y−x. Thus their longest common initial word has length exactly v₃(y−x). For any survivor whose first J+L residues are nonzero, all J+1 length-L binary words starting at positions 0 to J are distinct when 5^J(n+1)≤3^(J+L). Indeed, 3^J(g^J(n)+1)≤5^J(n+1), so the positive differences of the relevant starting states are all below 3^L.

In a direct test of one million positive starts congruent to 2 modulo 3, summing the lengths of completed runs reproduced every original return time. The record 71-step trajectory from 19,684,709,423 used 19 accelerated rounds.
