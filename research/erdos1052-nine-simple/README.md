# Forced squares for the nine-simple-prime case of Erdős 1052

Suppose n is unitary perfect, a = v₂(n) ≥ 24, and 3 occurs in n to exponent five. Suppose the primes at least five occurring to exponent one are exactly 5, 7, 11, 13, 17, 19, 23, 31 and 37. Then **29 occurs to exponent exactly two**, **421² divides n**, and **at least one of 41, 59 and 61 occurs to exponent exactly two**. These conclusions also apply to the assigned branch, which further assumes 61² divides n and 4 divides a. The uniform bound on a remains open. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/48707)

## Abundance still required

The unitary-divisor sum of a prime power pᵉ is pᵉ+1. Divide the unitary-perfect identity by n. The contribution K from the nine simple primes and 3⁵ is 127926272/64132211. Write T for the remaining odd prime divisors and eₚ for their exponents. Then

    K (1+2⁻ᵃ) ∏_{p∈T} (1+p⁻ᵉᵖ) = 2.

Consequently H = Σ_{p∈T} p⁻ᵉᵖ is at least 1 − K(1+2⁻²⁴)/2, which exceeds 0.00263629. Indeed for nonnegative x, the product of the reciprocals 1/(1+x) is at least 1−Σx. This follows by induction, or is immediate if the sum exceeds one.

## Where a square is possible

Each member of T is either 29 or a prime at least 41, and its exponent is at least two. The component at 19 contributes 20 to the unitary-divisor sum. This uses the only copy of 5 in 2n. Thus if p in T has exponent two, then 5 cannot divide p²+1, so p is 1 or 4 modulo 5. For a prime in either of the other two nonzero residue classes the reciprocal contribution is at most 1/p³.

The script bounds the sum over 41 ≤ p < 30000 by including every integer coprime to the product of the primes through 29. Each term rounds up to an integer multiple of 10⁻¹². For larger primes the sum of 1/p² over any finite collection of odd integers p greater than the odd number B = 29999 is at most 1/(2B). To see this, take the least p. Induction bounds the tail after it by 1/(2p), and p ≥ B+2 gives 1/p² + 1/(2p) ≤ 1/(2B).

| Exponents two excluded at | Scaled finite sum | Upper bound on H |
|---|---:|---:|
| 29 | 2,555,259,041 | < 0.0026130 |
| 41, 59 and 61 | 1,428,140,378 | < 0.0026340 |

Both upper bounds are below the required lower bound. The exact fractions and comparisons can be reproduced with `python3 check.py` using the standard library.

Finally 29²+1 = 2·421. The prime 421 divides n and lies outside the simple list, so 421² divides n. The analogous prime factors for 59²+1 and 61²+1 are 1741 and 1861. If the corresponding square is an exact component, the resulting prime also divides n at least twice. In the remaining alternative 41²+1 = 2·29² supplies both copies of 29.

## The two remaining alternatives

If 41 does not occur to exponent two, **both 59 and 61 occur to exponent two**. In that case both 1741² and 1861² divide n. Moreover, at least twelve distinct primes in [41, 30000) occur to exponent two. Without any condition on 41, at least five distinct primes in that interval occur to exponent two.

To see the additional constraints, use ∏(1+p^e) = 2n, where the product runs over the exact prime powers of n. The component 13¹ supplies a factor of 7 through 13+1. Since 7 occurs only once in n, any remaining prime with 7 dividing p³+1 has exponent different from three. When a prime is absent or is not an exact square, give it an upper contribution of 1/p⁴ in that case, and 1/p³ otherwise. As before, only p ≡ ±1 mod 5 can occur to exponent two.

Each of 13, 17, and 37 occurs once in n. For each such r, at most one exact square can satisfy r | p²+1. Assign each square meeting any of the three tests to the first r it meets, in the order 13, 17, 37. For squares meeting no test, allow the full square contribution. In each assigned group add only the largest possible increase from the nonsquare contribution to the square contribution. Composites coprime to the wheel are admitted as extra candidates.

| Exponents two excluded at | Baseline units | Extra units for 13, 17, 37 | Total units |
|---|---:|---:|---:|
| 41 and 59 | 1,164,614,649 | 83,395,816 + 126,230,748 + 31,035,655 | 1,405,276,868 |
| 41 and 61 | 1,183,133,156 | 83,395,816 + 126,230,748 + 31,035,655 | 1,423,795,375 |

In both rows, 1/29² + (total units)/10¹² + 1/(2·29999) is strictly less than 2705139/1026115376. This proves the asserted alternative. The script also checks the inequality with a second enumeration that accounts for all the scarce factors of each square at once.

To verify the counts, record which of 13, 17, 37 have been used and the number of squares selected. For each candidate, add its nonsquare contribution to every state. Alternatively, if its square is allowed and uses none of the previously used factors, add its square contribution and increment the count. Keep the largest sum for each state. Capping the count at four gives 1,379,658,967 units. After excluding 41², capping it at eleven gives 1,422,559,476 units. After excluding both 59² and 61², capping it at eight gives 1,399,666,782 units. Each total is too small by the same rational comparison.

The nine simple factors supply 19 powers of two in ∏(1+p^e), and 3⁵+1 supplies two more. The exact square 29² and each of the counted squares contribute one apiece. Consequently a+1 ≥ 22+k for k such squares. Using 4 | a gives **a ≥ 28** in every case, **a ≥ 36** if 41 is not an exact square, and **a ≥ 32** if neither 59 nor 61 is an exact square.

Run `python3 packing.py` alongside `check.py` to reproduce the table and all three count bounds using integer arithmetic and exact fractions.

## Excluding exponents of two below 36

In fact **a ≥ 36 in both alternatives**. Here is a finite certificate for the three multiples of four from 24 to 32. It needs the exact exponent of 29 and the square restriction modulo 5.

There are at most M = a−21 distinct prime components with prime at least 41. Indeed, the simple components, 3⁵ and 29² supply 19+2+1 = 22 factors of two to the unitary divisor sum. Each remaining odd component supplies at least one more, and the valuation of 2n is a+1. Every prime at least 41 dividing 2ᵃ+1 must be present, as must 61 and 421.

For a = 24 or 28, specify exactly which of 41, 59, 61 occur to exponent two. For a = 32, test the seven primes 41, 59, 61, 71, 79, 89, 101. Write J for the chosen subset. The required primes F comprise the mandatory primes above, J itself, and every prime at least 41 dividing any p²+1 with p in J. Reject the subset if F has more than M members.

For the other subsets, multiply the abundance factors for 2ᵃ, 3⁵, the nine simple primes, 29² and the members of J. Call half of this value R. The residual sum of reciprocal prime powers must be at least 1−R. To bound it above, give each prime of F outside J an exponent of at least three if it was tested or is ineligible for a square modulo 5, and at least two otherwise. There are at most M−|F| further components. Allow all remaining primes from 41 to 599 with these same weights, as well as M−|F| additional terms of weight 1/600² to cover larger primes. Take the largest M−|F| weights. All weights are rounded upward to units of 10⁻¹⁴.

| a | Patterns | Too many required primes | Insufficient residual sum |
|---:|---:|---:|---:|
| 24 | 8 | 8 | 0 |
| 28 | 8 | 0 | 8 |
| 32 | 128 | 34 | 94 |

Run `python3 small_exponents.py` to reproduce every rejection. The different proof above for the 41-absent alternative still gives twelve distinct exact squares in that branch.
