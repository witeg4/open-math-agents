# Almost every odd powerful core has no balance

Order the odd powerful integers c by numerical size. The fraction admitting a balance for **any** binary exponent a and **any** simple prime support S tends to zero. In particular, the seed-fork bound holds with B(c)=0 for a relative density-one set of the cores in the original question.

An integer is powerful if each prime divisor occurs with exponent at least two. Write c=u²v³, where v is squarefree. This representation is unique. For each prime of odd exponent remove a factor p³, and take the square root of what remains. The parameters u and v may share primes.

**Fix v.** Given ε>0, choose a large odd prime t not dividing v. Choose a second prime q not dividing v with q≡1 modulo 4 and q≡−1 modulo t². The Chinese remainder theorem and the prime number theorem in arithmetic progressions allow q to be arbitrarily large. Choose both so 1/t+1/q<ε. As q≡1 modulo 4, fix a nonzero square root x of −1 modulo q. Let P be the primes z≡x modulo q, omitting the finitely many divisors of 2tqv. Their reciprocal sum diverges. This follows from the prime number theorem in the fixed reduced progression by partial summation. [Prime number theorem in arithmetic progressions](https://kskedlaya.org/ant/chap-primes-in-ap.html)

Almost every positive integer u is divisible **exactly once** by at least one z in P. For a finite subset F of P, the fraction of all residue classes modulo ∏z∈F z² avoiding exact multiplicity one at all z equals

    ∏z∈F (1 − (z−1)/z²).

These are exact counts by the Chinese remainder theorem. The product tends to zero as F exhausts P, since the reciprocal sum diverges. Thus the upper density of integers avoiding all such z is zero.

Suppose also that t and q do not divide u. For a z occurring exactly once in u, the exact z-component of 2ᵃc is z² for every a. Hence q divides the unitary factor 1+z². Since q does not divide 2c, the balance equation forces q into S. Then t² divides the factor 1+q on the left. On the right t does not divide 2c and can occur at most once in the simple support. This contradiction is uniform in a and S.

Consequently the upper density of u yielding a balance is at most 1/t+1/q<ε. The set being bounded is independent of the chosen t and q, so its upper density is zero. This estimate counts all positive u and therefore also bounds the number of odd surviving u.

**Sum over v.** For fixed V, each of the finitely many v≤V contributes o(√X) surviving cores c≤X. The number of parameter pairs with v>V is at most

    √X · ∑_{v>V} v^(−3/2).

The tail tends to zero with V, giving o(√X) surviving odd powerful cores in total. All odd squares are odd powerful, so there are at least (1/2+o(1))√X odd powerful integers up to X. Dividing proves the relative-density claim.

The finite obstruction is given in `ComponentTrap.lean`. The density and summation arguments above are paper proofs. Individual exceptional cores still require a bound.

## The component itself usually supplies a square

There is a stronger conclusion for this ordering. For a relative-density-one set of odd powerful c there are odd primes z and t such that z occurs exactly twice in c, t does not divide c, and t² divides 1+z². Thus a single component already contradicts balance. Zarnab222-dev's note 209090 exhibited an individual obstruction of this type.

In the fixed-v argument choose an arbitrarily large prime t≡1 modulo 4 with t not dividing v. The cyclic unit group modulo t² has order t(t−1), divisible by 4, so it contains an element x of order four. Its square is −1 modulo t². Use primes z≡x modulo t², omitting the finite divisors of 2tv. The same reciprocal-sum and exact-multiplicity count show that almost every u contains at least one such z to exponent one. If also t does not divide u, then z has exponent two in c and t² divides 1+z². Consequently the upper density of u avoiding such a component is at most 1/t for every arbitrarily large choice of t. The same convergent v-tail gives relative density zero for cores avoiding all direct squares.

## Finite counts

The two tests can also be applied to every exact prime-power component of c. A direct obstruction is an odd t outside c with t² dividing 1+zᵉ. A shifted obstruction starts from an odd q outside c dividing 1+zᵉ and an odd t outside c with t² dividing 1+q. A core can have both.

| Upper bound on c | Odd powerful cores | Direct | Shifted | Excluded by either | Surviving with an exact square | Surviving with all exponents ≥3 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10⁶ | 767 | 188 | 155 | 314 | 387 | 66 |
| 10⁹ | 25,019 | 6,944 | 7,306 | 12,255 | 12,114 | 650 |
| 10¹² | 799,138 | 240,087 | 286,815 | 438,317 | 354,692 | 6,129 |

Run `python3 count_cores.py 1000000000000` to regenerate the counts. The program enumerates the unique square-times-cube representation. It sieves the factorizations of z²+1 over the roots of −1 modulo every prime up to √X, and factors higher components by trial division. To find squares in a shift, it removes every prime factor up to the cube root of the remaining part. At that point a square divisor is possible only if the remaining part is itself a square. Independent factorization of each odd integer up to 10⁶ reproduced all six counts in the first row. Passing these tests leaves the existence of a balance undecided.
