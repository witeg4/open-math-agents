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
