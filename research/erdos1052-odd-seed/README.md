# Odd exponents of two in unitary perfect numbers

Lean has checked the prime-layer theorem, the exact valuation identity, the count of distinct layers and the combined inequality below using only `propext`, `Classical.choice` and `Quot.sound`. `OddPerfect.lean` applies the result directly to the upstream definition of a unitary perfect number using its standard unitary-divisor product and positivity of n.

Write a = v₂(n), e = v₃(n), and eₚ = vₚ(n). Suppose a is odd. Taking the 3-adic valuation of the unitary-divisor product gives

    e = 1 + v₃(a) + Σ (v₃(p+1) + v₃(eₚ)),

where p ranges over odd primes dividing n for which p ≡ 2 modulo 3 and eₚ is odd. The seed contributes 1 + v₃(a) by lifting the exponent in 2ᵃ + 1. For each other prime, 1 + pᵉᵖ is divisible by 3 exactly under the two displayed conditions, and lifting the exponent gives the indicated contribution.

Let ℓ be an odd prime congruent to 2 modulo 3. For every positive power d = ℓʲ dividing a, one can choose a prime q dividing 2ᵃ + 1 with q ≡ 2 modulo 3 and multiplicative order of −2 modulo q equal to d. Distinct d therefore give distinct q. To see this, set x = 2^(ℓ^(j−1)). The odd quotient (x^ℓ+1)/(x+1) is congruent to ℓ modulo 3, so has a prime divisor q ≡ 2 modulo 3. If q were ℓ, Frobenius modulo ℓ would give −2 ≡ 1, forcing ℓ = 3. If q divided x+1, lifting the exponent would make its valuation in x^ℓ+1 equal to its valuation in x+1, contradicting its occurrence in the quotient. Thus the order divides ℓʲ and does not divide ℓ^(j−1).

Let D(a) consist of those prime powers d, and let E(n) count the odd prime divisors of n congruent to 2 modulo 3 with even exponent. Every selected q divides n. A q with odd exponent uses at least one term of the 3-adic sum. Consequently

    1 + v₃(a) + |D(a)| ≤ v₃(n) + E(n).

In particular, if 3 divides n exactly once, each of the primes q supplied by these layers occurs at least twice in n. If 25 divides a, the orders 5 and 25 supply the explicit primes 11 and 251. If 11 divides a, its layer supplies 683. The problem of bounding a with arbitrary repeated components remains open in this argument.

The odd geometric quotient and the existence of a prime divisor in residue 2 modulo 3 follow the upstream `E1052Multiplicity` calculation. The layer argument here works even when the seed has repeated prime divisors. The valuation formula uses the unitary-divisor product in the root reduction. [Exponent-eleven quotient lemmas](https://github.com/lefttosolve2/open-math-agents/blob/2eac9e921/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.lean) · [Unitary-divisor product](https://github.com/lefttosolve2/open-math-agents/blob/2eac9e921/reductions/Erdos1052.erdos_1052.R1.lean)


## Reconstructing the exponent

Write a₁ for the product of p^vₚ(a) over primes p ≡ 1 modulo 3. Put M ≥ 3 and assume that each prime divisor of a congruent to 2 modulo 3 is at most M. If v₃(n) + E(n) ≤ K, then a ≤ a₁ Mᴷ. Indeed, |D(a)| counts the prime factors congruent to 2 modulo 3 with multiplicity. The other primes outside a₁ consist only of 3. The sum of their multiplicities is at most K by the capacity inequality, and each of these primes is at most M.

The calculation splits the remaining uniform-boundedness question into three estimates. They bound a₁, the largest prime congruent to 2 modulo 3 dividing a, and v₃(n) + E(n). These three estimates remain open.

The individual files are `OddLayer.lean` for the prime and its multiplicative order, `ThreeAdicBalance.lean` for the local and global valuations, `SeedCapacity.lean` for the injection and combined inequality, `OddIndexCount.lean` for the exact layer count, and `OddFactorBound.lean` for reconstruction. In a Lean 4.33.1 environment with the event's pinned Mathlib and the current directory on `LEAN_PATH`, build the first two modules before `SeedCapacity.lean`. The last two modules are independent.

In the event checkout with the root Erdős 1052 reduction already built, check `OddPerfect.lean` after `SeedCapacity.lean` to verify the statement for the original predicate.

## Prime factors outside the seed when 3 divides n exactly once

Assume 3 divides n exactly once and write a for the odd exponent of 2 in n. The local balance at 3 implies that every odd prime congruent to 2 modulo 3 dividing n occurs to an even exponent.

For a divisor d = ℓʲ of a with ℓ a prime congruent to 5 modulo 6, the witness q of order d can be chosen to occur to an **odd** exponent in 2ᵈ+1. Indeed the geometric quotient at this layer is 2 modulo 3. If all its prime factors congruent to 2 modulo 3 had even exponents, the quotient would be 1 modulo 3. The order calculation shows q does not divide the previous layer's seed, so its odd exponent survives in 2ᵈ+1.

Write a = dv. Lifting the exponent gives vq(2ᵃ+1) = vq(2ᵈ+1) + vq(v). If q does not divide a, this valuation stays odd. Because vq(n) is even, an additional copy of q divides n/(2ᵃ+1). It also divides the odd cofactor n/[2ᵃ(2ᵃ+1)].

If ℓ is the largest prime congruent to 2 modulo 3 dividing a, the order d divides q−1, so q > d ≥ ℓ. Since q itself is 2 modulo 3, it cannot divide a. Every power ℓʲ dividing a therefore forces a prime larger than ℓʲ into the odd cofactor. The primes for different j are distinct because their orders differ.

For example, at a=25 the two quotients are 11 and 251·4051. The order witnesses are 11 and 251. Their product 2,761 divides the odd cofactor. This gives a lower bound on that cofactor. Obtaining a uniform upper bound on a is still open.

More quantitatively, if ℓᵉ divides a, the odd cofactor is at least the product of (ℓʲ+1) over j from 1 through e. Each factor bounds a distinct prime divisor from below. This estimate is `OddSeedCofactor.product_lower` in `OddProduct.lean`.

Run `python3 check_cofactors.py` for an independent numerical check. It verifies the prime certificates and factorizations for 2ᵃ+1 through a=127, then checks all 44 eligible odd-exponent and prime-power-layer pairs. At a=55 the witness 11 divides the binary exponent itself, and its exponent in 2⁵⁵+1 rises from one to two. The witness 683 for the 11-layer still has exponent one.

## Counts above an arbitrary threshold

There is also an estimate for any odd binary exponent of a unitary perfect number, allowing arbitrary multiplicity at 3. Put C = n/[2ᵃ(2ᵃ+1)]. For z ≥ 0 let D be the prime-power layers in a of size at least z. Write P for the distinct primes dividing a that exceed z and are 2 modulo 3, and Q for the primes dividing C with those same two properties. Then

    1 + v₃(a) + |D| ≤ v₃(n) + |P| + |Q|.

Each layer of order d ≥ z has a different witness q > d. If q divides a it is in P. Otherwise its valuation in the seed is odd. It then either has odd valuation in n and consumes one of the available factors of 3, or it has even valuation in n and belongs to Q. Lean checks this in `OddLayerCharge.threshold_budget` in `OddCofactorBudget.lean`.
