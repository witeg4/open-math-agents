# Checking a prescribed exponent of two

Suppose n is unitary perfect and its 2-adic valuation is a. Write its odd prime powers as x=p^e, one per distinct p. The unitary divisor sum gives two exact equations.

    ∏ (1+1/x) = 2^(a+1)/(2^a+1)
    ∑ v₂(x+1) = a+1

These tests cover arbitrarily large n. A proof file stores a finite tree in preorder. A positive entry requests a split on that odd prime. If the prime is optional, one child omits it. All remaining children give its exponent the least permitted value, the next value, or a lower bound of two more. A zero requests a fresh contradiction from the verifier. No numerical product bounds come from the proof file.

**Forced divisibility.** The product of 2^a+1 and the terms x+1 from fixed rows divides 2n. The checker extracts proved prime powers from this product. An absent prime cannot divide it. At a fixed prime the exponent cannot exceed the exponent in n. At every other prime a positive incoming exponent gives a mandatory new row and a lower bound on its exponent. Partial factorization suffices because every extracted factor is established by division.

**Admissible exponents.** For a fixed prime q with exponent f and t known incoming copies, q^(f−t+1) cannot divide an additional row p^e+1. An absent q similarly forbids divisibility by q. For e=2^h u with u odd, if p^(2^h) ≡ −1 modulo a forbidden modulus, the whole class is impossible. The checker applies this test for h=0,1,2 and allows every remaining multiple of eight. For each class the smallest exponent at least the mandatory floor gives an upper bound on 1+1/p^e. The cost in the second equation is constant on each class. For odd e it is v₂(p+1), and for even e it is one.

**Large primes.** Let L be the remaining budget in the second equation. There can be at most L additional rows. Find L distinct optional primes congruent to one modulo four at which exponent one passes the modular tests. Let C be the largest representative. Any optional prime larger than C can be replaced in the upper-bound computation by a previously unused representative. It costs one and contributes at least as much. If s rows were already assigned representatives and t outside rows remain, s+t≤L, so replacements can be made distinctly. Mandatory primes are included individually regardless of size. The cutoff limits the size of the calculation while preserving the bound for every actual prime.

**Final product test.** For each remaining budget the verifier maximizes the product over the finite options, using exact rational arithmetic. Mandatory rows must appear. Optional rows can be omitted. If multiplying the resulting upper bound by the product of the fixed rows gives less than the required target, that branch is impossible. A fixed product above the target also closes a branch. Equality is checked separately, so an actual solution at a leaf fails verification.

Run with Python 3.10 or newer and assertions enabled.

    python3 verify_fixed.py 12 fixed-12-proof.json.gz

The certificates can be read without the search program. This calculation uses the unitary product identity directly and does not assume a lower bound on the number or size of the odd components. Wall's 1988 paper gives those distinct types of restriction. [Wall, New unitary perfect numbers have at least nine odd components](https://www.fq.math.ca/Scanned/26-4/wall.pdf).

For example, when a=11 the binary term is 2049 = 3·683, so 3 is mandatory. The entire branching proof splits once. For exponents of 3 equal to 1, equal to 2, and at least 3, the calculated upper bounds are respectively 5923303424/3158597019, 71652864000/36756067777 and 2232703242240/1216819296407. Each is strictly below the target 4096/2049.

Independently replayed exclusions are listed below. Each row gives the exact exponent of 2 in n and the number of nodes checked.

| Exponent | Proof tree nodes |
|---:|---:|
| 8 | 25 |
| 11 | 4 |
| 12 | 14,200 |
| 13 | 7 |
| 15 | 20 |
| 17 | 31 |
| 19 | 718 |

At exponent 12 the checker independently closed 3,827 leaves by the upper product bound, 1,924 by incompatible valuations, 335 by the lower product bound and 4,459 by the binary budget. As positive controls the search recovered 60 at exponent 2 and 87,360 at exponent 6.

## Complete classification through exponent 15

Ordering the odd prime powers by size gives a second exhaustive method. Running it at every positive binary exponent from 1 to 15 returns precisely 6 and 90 at exponent 1, 60 at exponent 2 and 87,360 at exponent 6. It returns an empty solution set at every other exponent in this range, including 14. The fifth known number has exponent 18. The conclusion is an exact finite-exponent restriction, independent of a bound on the size of n.

    for a in $(seq 1 15); do python3 replay_ordered.py "$a"; done

At a partial solution write A/B for the remaining product of (x+1)/x in lowest terms or before cancellation, and L for the remaining number of factors of two available. Every further odd prime-power component x must exceed the previous x and satisfy x≥B/(A−B) when A>B. Mandatory primes come from the already fixed factors of the unitary divisor sum. For a trial minimum y, each mandatory prime p contributes at most (w+1)/w, where w is its least power at least y with exponent large enough to cover the known incoming copies. If h mandatory primes remain, the other components contribute at most ((y+1)/y)^(L−h). This is a monotone upper bound on the remaining product and tends to one.

The verifier finds the largest y for which that bound can still reach A/B by doubling and integer bisection. It enumerates every admissible next prime power in the resulting finite interval. A missing prime-table entry or an exhausted node budget raises an error. When only mandatory primes remain it enumerates their powers directly at any size. Ordering ensures that a genuine solution is included, and the positive binary cost of every row bounds the recursion depth by a+1. Equality at a leaf is checked in the original unitary product.

At a=14, one implementation visited 90,416 states and used 1,038 finite branching intervals. The standalone verifier discards 62,698 incompatible children before recursing and visits the other 27,718 states. Its prime table extends to two million and all intervals requiring an optional prime fit inside that table; arbitrarily large mandatory powers are still included. At a=12 its conclusion also agrees with the earlier, separately structured 14,200-node certificate.
