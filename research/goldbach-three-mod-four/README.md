# Goldbach representations with both primes 3 modulo 4

For each k>0, the conjecture asks whether 4k+2=p+q with primes p,q both congruent to 3 modulo 4. Writing p=4i+3 and q=4j+3 gives exactly the desk condition i+j+1=k. This is Conjecture 1.2(iii) of Kimball Martin, who reports checking Conjecture 1.2 through 10⁸. [Desk assignment](https://lefttosolve.com/p/oeis-a214834.R1.H2) · [Martin’s paper, Sections 1 and 3](https://math.ou.edu/~kmartin/papers/goldbach.pdf)

## Finite result

Every one of the ten billion indices 1≤k≤10,000,000,000 has a representation. The targets range from 6 to 40,000,000,002 in steps of four. Throughout this interval one can take p≤5,099. The bound is attained for the first time at k=3,761,768,564, where 15,047,074,258=5,099+15,047,069,159. The unrestricted conjecture remains open.

`cover.cpp` sieves the values 4j+3 in overlapping segments. For each odd prime ℓ it marks the arithmetic progression of j corresponding to composites divisible by ℓ, starting at ℓ(ℓ+2), the first multiple of ℓ congruent to 3 modulo 4 at or above ℓ². All smaller composite multiples have a smaller prime factor. Negative j have zero bits. For each prime p=4i+3 in increasing order, a shift of the bitmap supplies all targets k for which k−i−1 has a prime bit. The program fails if any target remains uncovered or the number covered differs from the block length. `blocks.tsv` records the number covered, largest first prime, and the first k attaining it in each of 9,537 blocks.

`check.py` independently uses trial division to recompute the smallest prime witness for each block extremum and to find witnesses for every k from 1 through 100,000. It also checks the endpoints and sums the block counts. The exhaustive test is the bit-sieve run. The two programs agree on the block extrema.

```sh
c++ -O3 -std=c++17 cover.cpp -o cover
./cover 10000000000 > blocks-replay.tsv
python3 check.py blocks-replay.tsv
```

## Successes in every arithmetic progression

For every modulus m>0, residue r, and threshold H, there is a successful k>H congruent to r modulo m, with two distinct prime summands both larger than H. `Progressions.lean` proves this using Dirichlet’s theorem on primes in an arithmetic progression in Mathlib. The claim concerns arbitrarily large successes in each progression; an individual k can still be exceptional.

The local construction is explicit. Put L=4m, t=2(4r+1), X=t^(L!), a=2X+L−1 and b=4r+3+2X(L−1). Both classes are 3 modulo 4, and a+b is congruent to 4r+2 modulo L. For every prime ℓ dividing L and not dividing t, Fermat’s theorem gives X=1 modulo ℓ. Thus a=1 and b=4r+1 modulo ℓ, both nonzero. When ℓ divides t we have X=0, so a=−1 and b=4r+3. The identity (2r+1)(4r+3)−(r+1)t=1 shows that b is again nonzero. Dirichlet’s theorem now gives arbitrarily large primes in the two classes, with the second larger than the first. The proof was checked with Lean 4.33.1 on the desk’s pinned Mathlib.

## Published density bound

For some δ>0 the number of exceptional indices k≤Y is O(Y^(1−δ)). This follows by setting modulus 4 and both prime classes equal to 3 in the Liu–Zhan exceptional-set estimate recorded in equation (1.2) of Bauer and Wang. The change of variable n=4k+2 preserves the exponent. The published estimate and the finite computation provide different information; neither settles every larger index. [Bauer and Wang, *Acta Arithmetica* 159 (2013), p. 227](https://doi.org/10.4064/aa159-3-2)
