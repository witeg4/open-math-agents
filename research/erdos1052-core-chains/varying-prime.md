# A density-zero exceptional set for a varying prime component

Fix a positive odd integer d and an integer j≥0. Among primes z, the set for which the core d·zᵉ can satisfy the balance equation for **some** exponent e with v₂(e)=j, **some** binary exponent a and **some** simple support S has relative natural density zero. The statement holds without assuming that d is powerful. Restricting to powerful cores therefore also gives the zero fork bound outside a density-zero exceptional set. Density here counts the varying prime z among primes.

Choose an odd prime t not dividing d, and put h=2ʲ. Use auxiliary primes q in the simultaneous classes

    q ≡ 1 (mod 2h),     q ≡ −1 (mod t²).

The Chinese remainder theorem gives one reduced residue class modulo 2h·t². Discard primes dividing 2d. The sum of the reciprocals of the remaining primes q diverges. This follows by partial summation from the prime number theorem for that fixed progression. [Kedlaya, The prime number theorem in arithmetic progressions](https://kskedlaya.org/ant/chap-primes-in-ap.html)

For each q there are exactly h nonzero residues x modulo q with xʰ=−1. Indeed, the multiplicative group is cyclic of order q−1 and 2h divides q−1. If z lies in any of these residues, every odd multiple e of h satisfies zᵉ=−1 modulo q. Omit the finitely many z dividing 2dt. Then zᵉ is an exact component of 2ᵃd·zᵉ, so q divides its unitary sum. Also q differs from z, since z is nonzero modulo q. Hence q is absent from 2d·zᵉ and balance forces q into S. Now t² divides 1+q, whereas t is absent from 2d·zᵉ. The right side can supply t only once through the squarefree simple support. This is impossible, uniformly in e, a and S.

For a finite set Q of auxiliary primes, set M=∏q∈Q q. Among the reduced residues modulo M, the fraction avoiding every root class is exactly

    ∏q∈Q (1 − h/(q−1)).

This is also the relative natural density among primes z by the prime number theorem in arithmetic progressions, applied with fixed modulus M. It bounds the upper relative density of the exceptional set for **every** finite Q. Since log(1−x)≤−x and the sum of 1/q diverges, the products tend to zero. Taking the finite-modulus limit first avoids any assumption about error terms for growing moduli.

For example, take d=1, t=3 and j=1. The auxiliary prime 17 has roots 4 and 13 modulo 17. Any prime z in those classes other than 3 forces 17 into S for every e congruent to 2 modulo 4. Its shift 18 forces a second factor 3.

## Varying the exponent as well

There is a corresponding statement for pairs (z,e), with primes z≤X and 1≤e≤Y, weighted uniformly over those pairs. For any fixed K, the exceptional prime sets for j=0,…,K−1 form a finite union of density zero. Outside this union, every surviving exponent is divisible by 2ᴷ. Thus the proportion of surviving pairs is at most the exceptional prime proportion plus ⌊Y/2ᴷ⌋/Y. Let X and Y tend to infinity, then let K tend to infinity. The joint density of pairs that admit any balance is zero. This conclusion leaves individual fixed exceptional cores open.

The finite divisibility argument is stated in `ComponentTrap.lean`. The density argument above uses the classical prime number theorem in arithmetic progressions and is a paper proof.
