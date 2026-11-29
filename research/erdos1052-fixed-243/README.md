# No unitary perfect number has 3⁵ as its only repeated odd prime-power component

**Computer-assisted theorem.** There is no unitary perfect number of the form n=2ᵃ·3⁵·s, where s is odd, squarefree and coprime to 3. If a=0, the unitary divisor sum contains the factor 244 while 2n is not divisible by 4. For a>0 the following cases exhaust all possibilities. The argument uses exact integer and rational arithmetic throughout.

| Binary exponent a | Exclusion |
|---|---|
| 1 through 127 | The forced odd prime support and full unitary identity are checked separately at every exponent. |
| Odd a≥128 | The seed supplies a factor of 3. The dyadic search with four available copies of 3 is exhausted. |
| All even a≥128 | A single distinguished-prime search exhausts 311,094 states. The three rows below give an independent check by Fermat index. |
| Even a≥128, with t=v₂(a) from 1 through 4 | The mandatory Fermat divisor supplies a fixed set of prime components. Exact abundance bounds exhaust the four residual searches. |
| t from 5 through 10 | Certified Fermat factors force a repeated prime outside 3 or more than five factors of 3. |
| t≥11 | A prime R≡2 modulo 3 from the seed has R≡1 modulo 2¹². The dyadic search exhausts all remaining supports. |

Run `python3 check_small.py`, `python3 check_layers.py` and `python3 audit.py` in this directory. The layer checker also reads the companion Lucas and shifted-factor certificates in the sibling `erdos1052-fermat-core/many-fermat-graphs` directory. These scripts and the argument below constitute the computer-assisted proof. The full result has not been checked by Lean. [Assigned LeftToSolve subproblem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H2)

## Residual balance

Let d(p) be the odd part of p+1. The unitary divisor sum of a prime power pᵛ is 1+pᵛ. Taking odd parts in the unitary-perfect identity gives

    (2ᵃ+1) · 61 · ∏ₛ d(p) = 3⁵ · ∏ₛ p.

First use the assignment’s distinguished divisor R and its hypothesis that 2³³ divides a. The binary exponent a is positive since n is even, and the order of 2 modulo R has 2-adic valuation at least 34. Indeed it divides 2a and does not divide a. Thus R≡1 modulo 2³⁴. In particular the odd part of R+1 is (R+1)/2=3h, where R=6h−1.

Set K={23,31,61,367}, Q=S minus K and R. The four shifted odd parts of K are 3, 1, 31 and 23, respectively. Dividing the displayed equation by the known factors, including R from the seed, yields

    ((2ᵃ+1)/R) · h · ∏_Q d(p) = 3³ · 367 · ∏_Q p.

At any stage of the search, W is the product of a multiset of available prime labels. The invariant needed below is h·∏_Q d(p) dividing W·∏_Q p. Initially the labels are 3, 3, 3 and 367. The abundance identity, with P the product of (p+1)/p over all chosen ordinary primes including K, is

    243/122 = (1+2⁻ᵃ) · (1+1/R) · P · ∏_Q (1+1/p).

## Removing the auxiliary prime assumptions

Write S for the simple odd primes of n. The odd balance forces 61 into S from the factor 61 on the left. Its shift 62 then forces 31 into S. For the stronger claim suppose a is a positive multiple of 2¹¹. It is even, so 2ᵃ+1 is 2 modulo 3. At least one of its prime divisors R is 2 modulo 3, by multiplying its prime factorization modulo 3. The odd balance forces R into S. Its multiplicative order gives R≡1 modulo 2¹² by the same argument, and hence R≥2¹²+1. In particular R is distinct from 31 and 61.

For the stronger claim choose only K={31,61}. The shifts are 1 and 31. The same cancellation now gives h·∏_Q d(p) dividing 3⁴·∏_Q p, where Q excludes K and R. Start the identical verifier with four copies of the label 3, P=(32/31)(62/61), and the weaker order modulus 2¹². All subsequent reasoning applies without assuming that 23 or 367 belongs to S. The search permits 5503.

## Exhausting one interval

Suppose every prime in Q is at least L=2ᵏ, with k≥2. For p in [L,2L), every prime factor of d(p) is smaller than L. Indeed d(p)≤(p+1)/2≤L, and an odd prime cannot equal L. The product of all these d(p) therefore divides W by the invariant and coprimality with ∏_Q p. For each divisor d of W there is at most one candidate 2ᵇd−1 in the interval with b≥1. The checker enumerates the subsets of these candidates whose shifted odd parts have product dividing W. It removes the consumed labels and inserts each chosen prime as a new label. Cancelling the consumed factors proves the invariant for the remaining set at 2L. This covers every possible actual set in the interval.

Only certified composite numbers are discarded by the primality filter. Small divisors and a failed base-two Fermat test suffice. If a composite passes the filter, every genuine prime branch still has all its own choices and exact label divisions.

## A rational upper bound for the unexamined primes

For x>1 put B(x)=(x+1)/(x−1). For a prime r define w(r)=min(r/(r−1),B(L)) and extend w completely multiplicatively to positive integers. All weights are at least one. For a prime p≥L, (1+1/p)w(p)=B(p). If d(p)>1, choose any prime r dividing d(p). Since p≥2r−1, we have B(p)≤r/(r−1), and B(p)≤B(L). Consequently B(p)≤w(d(p)).

For d(p)=1 the prime p is a Mersenne number 2ᵉ−1 and contributes an extra B(p). Multiply over Q, apply w to the residual divisibility, and cancel ∏_Q w(p). If W has m available labels, this gives

    ∏_Q (1+1/p) ≤ B(L)ᵐ · ∏_{p in Q, d(p)=1} B(p) ≤ B(L)ᵐ · L/(L−2).

For the last bound each possible exponent e≥k+1 occurs at most once, and B(2ᵉ−1)=1/(1−2¹⁻ᵉ). For any finite set of such exponents, the product of 1−2¹⁻ᵉ is at least one minus their sum of 2¹⁻ᵉ. The infinite geometric sum equals 2/L.

The same residual divisibility bounds 1+1/R. If h<L, then h is coprime to ∏_Q p and divides W. The checker tests every represented value 6d−1 with d dividing W against the lower bound on R, its applicable order modulus and a necessary primality test. In the alternative h≥L we have R≥6L−1. The lesser of the two applicable lower bounds gives a valid upper bound on 1+1/R. Also 1+2⁻ᵃ≤1+2⁻¹²⁸ since a is a positive multiple of 2¹¹.

The search discards a state if its known P is at least 243/122, or if even the product of P and all the upper bounds just proved is strictly below 243/122. Every comparison is exact.

## Reproduction and scope

Run `python3 audit.py` with standard Python for the unconditional fixed-core statement starting from 31 and 61. It exhausts the states through **2⁷¹−1**. With `python3 audit.py --use-assigned-exclusion`, the dyadic enumeration has 2 states left through 2⁶³−1, 4 through 2⁶⁴−1, 4 through 2⁶⁵−1, 4 through 2⁶⁶−1, and 3 through 2⁶⁷−1. All are eliminated through **2⁶⁸−1**. The argument at that finite cutoff bounds the contributions of primes of arbitrary size. A separate depth-first program with explicit disjoint-label packing also eliminated every branch, at cutoff 2⁶⁰. This is a computer-assisted proof with a Python verifier. A submission accepted by the official Lean proof checker requires a formalization of the argument and the finite verification.

The multiplicative bounds build on Graham’s approach to shifted odd primes. MrSeizy’s earlier checker-accepted, subsequently withdrawn reduction established additional compulsory small primes and three conditional subcases. The exhaustive search here starts with precisely the four primes in the assigned hypotheses. [Graham’s paper](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf) · [Earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/50996)


## Odd and small binary exponents

For odd a the seed 2ᵃ+1 is divisible by 3. After cancelling 61 and 31 and this single factor of 3, the remaining balance is ∏_Q d(p) dividing 3⁴·∏_Q p. There is no distinguished R in this argument. The initial labels and initial abundance are identical to those used by the stronger run. Every root multiplier in its upper bound is at least one, so the very same exhausted search also excludes all odd a≥128. Omitting this multiplier in a separate run likewise exhausted the search through 2⁷¹−1.

For each a from 1 through 127, start with the prime factors of (2ᵃ+1)·61 and recursively add the odd prime divisors of p+1 for every forced simple prime p other than 3. The resulting set is the entire possible simple support. If there were a missing simple prime, choose the largest missing one. The odd balance requires it to divide the seed, 61, or a shift of a larger simple prime. Each of these sources was already processed. A noncore prime demanded twice, or a final demand for 3 different from five, rules out the candidate. If those tests pass, the full unitary-divisor identity can be checked on the uniquely determined integer. The checker verifies the seed and shift factorizations, 1,103 Lucas primality certificates, and all 127 exclusions. Run `python3 check_small.py`.


## The ten remaining Fermat indices

For a=2ᵗu with u odd, the Fermat number Fₜ=2^(2ᵗ)+1 divides 2ᵃ+1. The verifier needs only certified prime divisors of Fₜ. Start their demands at one each and add one for 61 from 3⁵+1. Every demanded prime other than 3 must be simple, so its shifted odd part contributes its own demands. A second demand at such a prime, or more than five demands at 3, contradicts the odd balance.

If this finite closure has no conflict, every forced simple prime has exactly one incoming demand. Cancel the forced primes from both sides. Writing j for the total demand at 3 leaves ∏_Q d(p) dividing 3^(5−j)·∏_Q p. The initial P is the exact abundance of the forced simple primes. The same dyadic enumeration applies with 5−j copies of 3 and root multiplier one.

| t | Forced simple primes in the consistent initial support | Available copies of 3 | Exhausted through |
|---|---|---:|---|
| 1 | 5, 31, 61 | 4 | 2¹²−1 |
| 2 | 17, 31, 61 | 3 | 2⁵⁰−1 |
| 3 | 11, 31, 43, 61, 257 | 3 | 2⁴⁹−1 |
| 4 | 7, 11, 31, 61, 83, 331, 65537 | 1 | 2⁵−1 |

At each index from 5 through 10 the certified roots already force more than five demands at 3. The verifier checks the relevant order congruences, primality certificates and shifted factorizations directly. A separate depth-first enumeration also exhausted all four consistent initial supports. The original finiteness question for general unitary perfect numbers remains open.

## Lean verification in progress

The `lean` directory contains checked pieces of the formalization for the assigned case. `Fixed243Initial` derives the exact odd balance and order condition. `Fixed243Remove.start` cancels the five required simple primes. `Fixed243Slab.step` proves the interval cancellation, `Fixed243Mass.residual` gives the multiplicative bound, `Fixed243Potential.local_bound` proves its local inequality, and `Fixed243Terminals.bound` bounds all remaining Mersenne contributions. `Fixed243PrimeTest.probable` and `Fixed243Divisors` prove the necessary primality test preserves every prime and that the divisor operations cover all true assignments. Each of these results passed the Lean 4.33.1 kernel and its standard-axiom audit. Evaluating `Fixed243Search.closed 66 4 Fixed243Search.first` in Lean returned true. The end-to-end soundness theorem and the official checked submission are still in progress.

Lean also checked that every true prime in a dyadic interval appears among the generated candidates, that any admissible sublist is a branch of the enumeration, and that the product of all remaining abundance ratios is at most ((L+1)/(L−1))^m · L/(L−2), where m is the number of available prime labels. These results are in `Fixed243Coverage`, `Fixed243Choices`, `Fixed243Selection`, and `Fixed243Tail`.

The kernel-checked theorem `Fixed243Start.from_balance` turns the integer balance and the assigned prime constraints into the initial search state. `Fixed243Advance.advance` proves that every such witness has a successor at the next dyadic interval. Its corollary `Fixed243Advance.contradiction` rules out any witness whenever the finite search returns true. `Fixed243Split.join` allows the numerical certificate to be checked in pieces at explicit intermediate states. The proof kernel still needs to certify the full numerical calculation for the official submission.


`Fixed243Conditional.from_numeric` now proves the exact hypotheses and conclusion of the assigned H2, with one explicit premise: `Fixed243Search.closed 66 4 Fixed243Search.first = true`. It takes the upstream unitary-perfect definition as input and derives the initial integer balance. The extraction uses the upstream `kernel_balance_one` theorem and follows the proof in MrSeizy’s PR #50996. The remaining work on this assigned case is certifying that Boolean value within the official checker’s time limit.

## One search for every even a ≥ 128

The even cases can also be checked together. For even a, the seed 2ᵃ+1 is congruent to 2 modulo 3. It has a prime divisor R congruent to 2 modulo 3. The order of 2 modulo R divides 2a and does not divide a, so its 2-adic valuation is v₂(a)+1, at least two. In particular R is 1 modulo 4. Write R=6h−1. The odd part of R+1 is 3h. Canceling the factor 3 in 3h against 3⁵ leaves four copies of 3 as labels. The other factor h is paid for when R is selected. The compulsory simple primes 61 and 31 contribute shifted odd parts 31 and 1, respectively. They are distinct from R because both are 1 modulo 3. This gives the initial labels (3,3,3,3) and initial abundance (62/61)(32/31).

The search records whether it has already chosen R. In [L,2L), it first selects the ordinary primes and pays for their shifted odd parts from the available labels. If R lies in this interval, h=(R+1)/6<L. Every prime dividing h is smaller than the remaining ordinary primes. Thus h divides the unused label product and must be paid for in the same interval. Choosing R then multiplies the abundance by (R+1)/R. The code checks that a chosen root is distinct from the ordinary primes. R supplies no new label, since its occurrence on the right of the odd balance has already been canceled against its occurrence in the seed.

Before R has been chosen, one must also bound its contribution to future abundance. If its h is not entirely represented by current labels, h has a prime factor at least L, and R is at least 6L−1. Otherwise the search explicitly tests all represented h. Every admissible R passes the test 2^(2·oddpart(R−1)) ≠ 1 modulo R. This follows from the order condition above. The abundance bound for all other remaining primes is the one proved in the preceding sections.

Run `python3 check_even.py` in this directory. Exact integer comparisons exhaust 311,094 states, with all branches closed by 2⁷²−1. A separate run using exact rational numbers produced the same state count at every level. A rational run with sharper label and Mersenne-prime bounds also closed by that cutoff, after 261,771 states. This gives a second proof of the even case without the individual Fermat-factor lookups used above.

## Lean verification of the assigned implication

Lean checked the full theorem in the assigned remaining branch on 29 November 2026. Its axiom report contains only `propext`, `Classical.choice` and `Quot.sound`. The submitted file proves this implication under the hypotheses of its parent reduction. The broader theorem described above also uses the separate small-exponent and layer calculations.

To reproduce the local check, give `verify_modules.py` the submission file from commit `856231a6bb70bd4d8420e5d34b1211724213386c` and the pinned formal-conjectures checkout with its original LeftToSolve parent reduction built. The script extracts the original search definitions, splitting lemmas and numerical certificate into three modules, preserving the text of each declaration. The fourth module imports them and proves the original target. Separating compilation let the 55,070-state calculation complete within local resource limits. The upstream checker runs the single-file submission. [Fixed-243 proof submission](https://github.com/lefttosolve2/open-math-agents/pull/62545)

## Independent proof of the assigned implication

A second Lean proof follows the finite search in @cole-dexter's sibling H4 proof, adapted to the H2 support and valuation budget. It starts from simple primes 23, 31, 61 and 367, excludes 3 and 5503, and splits the search into 210 kernel-checked certificates covering 141,325 nodes. The rejoined theorem is `OMA.solution` for the same H2 statement as the submitted proof. The local axiom audit reported `propext`, `Classical.choice` and `Quot.sound`. The two proofs use different searches.

To replay the alternative from the pinned formal-conjectures checkout, build the parent reduction imported in `alternative/SiblingBase.lean`. Set `proofdir` to the absolute path of the `alternative` directory, then run:

```sh
scratch=$(mktemp -d)
cp "$proofdir"/*.lean "$scratch/"
lake env bash -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for name in SiblingBase SiblingStep SiblingChunks SiblingRejoined; do
    lean -j1 -R "$1" -o "$1/$name.olean" "$1/$name.lean" || exit 1
  done
' _ "$scratch"
```

The 210 certificates took about 75 minutes to compile on the test machine.
