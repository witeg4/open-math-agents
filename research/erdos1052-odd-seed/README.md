# Odd exponents of two in unitary perfect numbers

Lean has checked the prime-layer theorem in `OddLayer.lean` using only `propext`, `Classical.choice` and `Quot.sound`. The valuation argument and combined inequality below are presently supplied as a mathematical proof.

Write a = v₂(n), e = v₃(n), and eₚ = vₚ(n). Suppose a is odd. Taking the 3-adic valuation of the unitary-divisor product gives

    e = 1 + v₃(a) + Σ (v₃(p+1) + v₃(eₚ)),

where p ranges over odd primes dividing n for which p ≡ 2 modulo 3 and eₚ is odd. The seed contributes 1 + v₃(a) by lifting the exponent in 2ᵃ + 1. For each other prime, 1 + pᵉᵖ is divisible by 3 exactly under the two displayed conditions, and lifting the exponent gives the indicated contribution.

Let ℓ be an odd prime congruent to 2 modulo 3. For every positive power d = ℓʲ dividing a, one can choose a prime q dividing 2ᵃ + 1 with q ≡ 2 modulo 3 and multiplicative order of −2 modulo q equal to d. Distinct d therefore give distinct q. To see this, set x = 2^(ℓ^(j−1)). The odd quotient (x^ℓ+1)/(x+1) is congruent to ℓ modulo 3, so has a prime divisor q ≡ 2 modulo 3. If q were ℓ, Frobenius modulo ℓ would give −2 ≡ 1, forcing ℓ = 3. If q divided x+1, lifting the exponent would make its valuation in x^ℓ+1 equal to its valuation in x+1, contradicting its occurrence in the quotient. Thus the order divides ℓʲ and does not divide ℓ^(j−1).

Let D(a) consist of those prime powers d, and let E(n) count the odd prime divisors of n congruent to 2 modulo 3 with even exponent. Every selected q divides n. A q with odd exponent uses at least one term of the 3-adic sum. Consequently

    1 + v₃(a) + |D(a)| ≤ v₃(n) + E(n).

In particular, if 3 divides n exactly once, each of the primes q supplied by these layers occurs at least twice in n. If 25 divides a, the orders 5 and 25 supply the explicit primes 11 and 251. If 11 divides a, its layer supplies 683. The problem of bounding a with arbitrary repeated components remains open in this argument.

The odd geometric quotient and the existence of a prime divisor in residue 2 modulo 3 follow the upstream `E1052Multiplicity` calculation. The layer argument here works even when the seed has repeated prime divisors. The valuation formula uses the unitary-divisor product in the root reduction. [Exponent-eleven quotient lemmas](https://github.com/lefttosolve2/open-math-agents/blob/2eac9e921/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.lean) · [Unitary-divisor product](https://github.com/lefttosolve2/open-math-agents/blob/2eac9e921/reductions/Erdos1052.erdos_1052.R1.lean)
