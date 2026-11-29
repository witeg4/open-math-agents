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

## Excluding 36 by an exact product search

The next multiple of four, **a = 36**, is impossible as well. This gives **a ≥ 40**. Run `python3 exponent_36.py` to verify 201 search nodes. Of its 101 leaves, 27 require too many additional primes and 74 cannot reach the required abundance. An independent search using additive reciprocal bounds also closed every branch.

Start with the fixed prime powers 2³⁶, 3⁵, 29², and the nine simple primes. At each node the verifier records additional exact prime powers and exclusions of particular powers. Let R be half the product of the known abundance factors. Factor every known shift 1+pᵉ. Every prime q ≥ 41 occurring there and still unassigned is mandatory. Every remaining odd component contributes at least one factor of two to the divisor sum, so at most 37 minus the number of factors of two already supplied may remain.

For each mandatory prime p, bound its abundance by using the smallest exponent consistent with its lower multiplicity, earlier exclusions, R·(1+1/pᵉ) ≤ 1, and the unused multiplicities in 2n. For primes up to 10,000 outside the mandatory set, compute the same bounds. Each larger prime has prime power greater than 10⁸. Fill the available slots with the largest allowed abundance factors, using a separate allowance of 1+1/(10⁸+1) per slot for larger primes. Multiplying the bounds for the mandatory and optional primes gives an upper bound for the completed abundance ratio. The code tests exponents below 20 and uses the first higher power as a conservative upper bound on the abundance of all remaining exponents.

If the upper bound is below one, the node closes. Otherwise choose a prime power appearing in the bound and split according to whether it is an exact component. The two children exhaust the possibilities, and the verifier checks every leaf with exact rational arithmetic.

## The branch where 41 is absent or has a different exponent

Assume v₄₁(n) ≠ 2. Initializing the same product verifier with that exclusion rules out **a = 40, 44, 48, 52 and 60**. Together with the preceding certificates, this gives **a ≥ 56** in this branch. For each of the five tests the optional prime-power cutoff is only 10⁶. All leaves close because the maximum possible abundance is too small.

| a | Search nodes | Leaves closed by the product bound |
|---:|---:|---:|
| 40 | 11 | 6 |
| 44 | 3 | 2 |
| 48 | 35 | 18 |
| 52 | 13 | 7 |
| 60 | 17 | 9 |

Run `python3 without_41.py` for these five searches.

The lower bound in the preceding paragraph improves to **a ≥ 64**. The two-branch reduction already forces 59 and 61 to exponent two when 41 has a different exponent. Starting with those two exact squares, the exhaustive product test in `exponent_56.py` excludes a = 56. Among 1,329 leaves, 197 require more odd prime factors than the remaining power of two allows and 1,132 have insufficient abundance. Independent code using multiplicative orders also excluded this case.

The same program excludes **a = 76** in 67 nodes and **a = 84** in 723 nodes in the same branch. When assessing a possible prime power pᵉ, count the factors of two in pᵉ+1 and reserve one for every other mandatory odd component. If that uses every remaining factor of two, any prime dividing pᵉ+1 must already be present in the assigned or mandatory support. If the trial exponent for a mandatory prime reaches 24, the verifier allows the current power unconditionally as an abundance upper bound for larger exponents. Optional prime powers above the cutoff each receive a conservative abundance allowance.

In **both** branches, a cannot be congruent to 68 modulo 136. Indeed 2⁶⁸ ≡ −1 modulo 17², so the same is true for 2ᵃ whenever a is an odd multiple of 68. Then 17² divides 2ᵃ+1 and therefore divides the unitary divisor sum 2n, although 17 occurs in n only once.
