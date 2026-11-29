# The odd exponent in the cross-divisibility case of Erdős #1052

Consider the LeftToSolve step in which the two repeated odd primes are w and z, and w divides z^g+1. Write f and g for their exponents in n. Under this step’s hypotheses, **f must be even**. The proof below uses two finite computations with exact integer arithmetic. The upper bound on the exponent of 2 in the remaining even case is open.

## The two bases

The simple odd primes below 2100 are exactly K = {3,5,7,19,31,223,607}. Their unitary-divisor terms already supply 3,5,7,19 through 5+1,19+1,223+1,607+1. Each occurs once in 2n. For any further ordinary prime p, none of these four primes divides p+1.

Suppose f is odd. The [successor classification](../erdos1052-two-repeated) gives w in {3967,7933,8191,16381,19423}. The step supplies g = 2^s k, with k odd, s ≥ 1 and 2^(s+1) dividing w−1. Consequently w is 7933 or 16381, and in either case s = 1. If w = 16381, the odd exponent f is at least 11. Its values 3,5,7,9 are excluded by the forbidden primes 37,11,71 dividing the seeds w^3+1,w^5+1,w^7+1 respectively. For f = 9 the degree-three seed divides w^9+1. In either case f ≥ 3 because w is repeated.

## The lower bound on z

The hypotheses give z ≥ 54525953, z = 2 modulo 3, and z dividing the Fermat number F_t for t ≥ 20 with t outside {25,30,36,77}. The Fermat prime-divisor theorem gives z = 1 modulo 2^(t+2). Write z = 1 + 2^22 m. Then m = 1 modulo 3 and t ≤ 20 + v₂(m). For z below 2^42 the verifier enumerates this progression and squares 2 modulo each candidate to test every possible t. The full progression yields (23,167772161) and (36,2748779069441). The latter index is excluded by hypothesis.

For z = 167772161, the odd quotient g/2 makes z²+1 divide z^g+1. Its prime divisor 14073749003304961 must be an ordinary prime of n. Its successor has the prime divisor 7036874501652481, which must also be ordinary. That successor is divisible by the forbidden prime 911. The verifier includes Lucas primality witnesses for both intermediate primes. Therefore z ≥ 2^42.

## The finite abundance bound

The unitary-divisor identity gives the product of 1+p^(−e) over all prime powers p^e exactly dividing n as 2. Removing the seven fixed simple primes leaves the target T = 4196191/4194304. The seed w+1 forces the additional simple prime 3967 for w = 7933, or 8191 for w = 16381. Its abundance factor is included from the start. The binary exponent is at least 2^20. Writing Z = 2^42 and m = 3 or 11 as above, the three repeated components contribute at most

```text
(1 + 2^(−128)) (1 + w^(−m)) (1 + Z^(−2)).
```

At a search state let Q be the as yet unprocessed ordinary primes, all at least L. For p in Q let d(p) be the factor left in p+1 after removing all powers of 2, w and z. Keep a list B of ordinary prime factors still available from the processed terms. The invariant is

```text
product of d(p) over Q  divides  (product of B) × (product of p over Q).
```

Initially this follows prime by prime from the product of the unitary-divisor terms being 2n. Each ordinary prime occurs exactly once on the right. The four small suppliers above have already spent 3,5,7,19. For w = 7933, the term w+1 spends 3967 and the successor of 3967 spends 31, leaving B = [223,607]. For w = 16381, the term w+1 spends 8191, whose successor is a power of two, leaving B = [31,223,607].

Set C(x) = (x+1)/(x−1) and assign each ordinary prime q the weight W(q) = C(max(L,2q−1)). Extend W multiplicatively to positive integers, with W(1) = 1. If d(p)>1, choose a prime q dividing it. Since p+1 is even, p ≥ 2q−1. The identity C(2p−1) = p/(p−1) and the monotonic decrease of C give

```text
(1 + 1/p) W(p)  ≤  C(p)  ≤  W(q)  ≤  W(d(p)).
```

If d(p) = 1, the first inequality still bounds the left side. Multiply over Q, use the divisibility invariant and W(q) ≥ 1, and cancel the weights of Q. The remaining abundance is at most the product of W over B times the product of C(p) over the primes in Q with d(p) = 1.

Each such p has p+1 = 2^k w^i z^j with k ≥ 1. For j = 0, i ≤ 5 and k ≤ 100 the verifier enumerates the candidates, applying the saturated-prime exclusions and necessary Fermat congruences. Any composite that passes these tests only enlarges the upper bound. For the remaining triples, write C(p) = 1/(1−2/(p+1)). If I is the sum of w^(−i) for 0 ≤ i ≤ 5, the sum of 2/(p+1) over all omitted triples is at most

```text
D = 2w/((w−1)(Z−1)) + 2(w/(w−1)−I) + 2I/2^100.
```

The terms sum the geometric series for j ≥ 1, then j = 0 and i ≥ 6, then the remaining strip with k > 100. Since D < 1 and the product of (1−u) for a finite family with nonnegative u and sum below 1 is at least 1 minus their sum, 1/(1−D) bounds the entire omitted product.

The search starts at L = 2048. It closes a branch when its exact processed abundance reaches T, because the repeated components still contribute strictly more than 1. It also closes a branch when the upper bound just proved falls below T. Otherwise L < Z in every visited branch. For p in [L,2L), removing powers of 2 from p+1 leaves an odd number smaller than L. Consequently z does not occur and d(p) is coprime to every unprocessed prime. The invariant implies that the product of d(p) for the chosen primes in this interval divides the product of B. The verifier enumerates p+1 = 2^k w^i d for each divisor d of that product and tests every permitted subset. It removes the chosen divisors from B, appends the chosen primes and doubles L. Cancelling the chosen divisors in the invariant proves the invariant for the new state.

All 416 visited states for w = 7933 and all 1,017 for w = 16381 close. The lower and upper comparisons use exact rational numbers.

## Replay

```sh
python3 verify_fermat_window.py
python3 verify_abundance.py
```

## A lower bound on the larger repeated prime in every case

The same cross-divisibility assumptions imply **z ≥ 2^50**, including when f is even. Once f is known to be even, the [four seed layers](../erdos1052-two-repeated) give 32 dividing f.

The two repeated primes are distinct. Both exceed 4, so the factor (z+1)/(z−4) in the given envelope is greater than 1. Thus (w+1)/(w−4) < 2101/2097, which gives 4w > 10501. Together with 4 dividing w−1 and w ≤ 24989, this leaves exactly 1185 primes w.

For each permitted index t the progression sieve tests every possible Fermat prime below 2^50. It skips only multiples of small primes that are strictly smaller than the candidate, and then tests the defining congruence by modular exponentiation. The resulting pairs (t,z) are (21,4485296422913), (23,167772161) and (26,76861124116481).

For each pair (z,w), calculate the order o of z modulo w using the complete factorization of w−1. The replay checks that the claimed power gives 1 and division of the order by any prime factor destroys that equality. Since z^g is −1 modulo w, o is even and g is an odd multiple of j = o/2. Because g is even, 4 must divide o. For each remaining pair, the prime factor paths start at z^j+1. All intermediate ordinary primes have a successor that must supply its odd factors to n.

Two paths use a larger mandatory seed. In those pairs w is 2 modulo 3. Write N = z^g+1. Its factor of 2 occurs exactly once, and N/2 is 1 modulo 3. Among its odd prime factors only w can be 2 modulo 3. Indeed, 5 is already supplied by the successor of 19, z does not divide its own term, and every other ordinary prime 2 modulo 3 would supply a second 3 through its successor. It follows that the exponent of w in N is even. Since w divides N, w² divides it. The replay checks w² does not divide z^j+1. Writing z^j = −1+wc and g = jh with h odd, the binomial expansion modulo w² gives N = hwc modulo w². Hence w divides h and z^(jw)+1 divides N. These two lifted paths apply to (z,w) = (167772161,7937) and (76861124116481,2753).

| z | Excluded by order | Excluded by prime paths | Excluded by abundance |
|---:|---:|---:|---:|
| 167772161 | 389 | 796 | 0 |
| 4485296422913 | 375 | 810 | 0 |
| 76861124116481 | 401 | 783 | 1 |

The final entry is w = 19777, which cannot have an odd exponent by the five-base classification. Its specific z exceeds 2^46. With Z = 2^46, f ≥ 32, initial tag list [31,223,607] and initial abundance 1, the same exact weight argument above closes all 1302 visited states. One can now apply the stronger uniform cutoff 2^50 to the other even-exponent cases.

```sh
python3 check_large_window.py
python3 verify_cross_orders.py
```

The checked Lean lemmas `CrossSeed.two_bases` and `CrossSeed.exclude_small_root` prove the two-base classification and the forbidden-911 path. The two large intermediate primes have their own Lucas witnesses in `lean/CrossSeedPrimes.lean`. The imports for the successor classification and primality table are in the [two-prime formalization](../erdos1052-two-repeated/lean).

The Lean module `lean/CrossMass.lean` verifies the multiplicative weight bound and the finite product estimate for omitted positive terms. Its supporting modules are in the [fixed-243 formalization](../erdos1052-fixed-243/lean).

## Even exponents for 880 small repeated primes

For 849 of the 1185 admissible primes w, the abundance contradiction closes for **every** z ≥ 2^50 and every positive exponent f divisible by 32. The witness list contains the base and the number of visited states. The searches for these bases close after 388,168 states in total. A residue refinement closes another 31 bases after 31,956 states, leaving 305 possible bases.

Here B starts with 31, 223 and 607, the initial abundance is 1, and the three repeated or binary factors are bounded using a ≥ 128, f ≥ 32 and g ≥ 2. If the processed ratio is R < T, every unprocessed simple prime p satisfies 1 + 1/p < T/R since the other factors contribute strictly more than 1. This lets the search skip empty dyadic intervals.

For a tag q in B, increase its donor lower bound by looking through the next six dyadic intervals. Assign each nonterminal donor whose stripped odd part uses only tags to its least such tag. Below both 64L and 2q min(L,Z)−1, a donor assigned to q cannot contain z or another unprocessed odd prime in its successor, since its successor would then be at least 2q min(L,Z). All possible donors this small are among the enumerated tag products times powers of 2 and w. Use the first such donor or the cutoff, whichever is smaller, together with the bounds L and 2q−1. For future primes use the original weight. Multiplying the resulting donor inequalities gives the same cancellation as above. An unresolved branch is retained whenever the search reaches its cutoff. All comparisons are exact.

Since z is 2 modulo 3, an ordinary prime p with p+1 = 2^k z must have k even. The total omitted weight for these terms is at most 2/(3Z), reducing the original tail bound by 4/(3Z). Also 2z−1 is a multiple of 3, so the first ordinary prime with z dividing p+1 is at least 4z−1. Slabs ending at or below this lower bound are safe to enumerate using w and the current tags alone. The second list records the 31 additional exclusions using these observations.

```sh
python3 verify_even_bases.py
```

## The larger repeated prime is at least 2^53

Extending the Fermat progression sieve to 2^53 introduces just two pairs. The first has index 29 and z = 2405286912458753. Among the 1185 possible primes w, 396 fail the multiplicative order test and 788 yield contradictory prime paths. In the paths at which the first exponent j is 4 modulo 8, the prime 36497409535529 divides z^4+1, and its successor is divisible by 9. At j = 512 the prime 1616066561 divides z^512+1, and its successor is divisible by the forbidden prime 11. Exact abundance rules out the final prime w = 18433 by the preceding test for z ≥ 2^50.

The other new pair has index 38 and z = 2917004348489729. The entire index is impossible. Cullen and Cunningham’s factor q = 3·2^41+1 of F₃₈ is greater than w and is 1 modulo 3, so q is an ordinary simple prime dividing n. Both q+1 and 223+1 are divisible by 7. Their contributions would give a second factor of 7 in 2n, contradicting its simplicity. The replay verifies the primality, Fermat congruence and successor divisibilities directly. [FermatSearch factor catalogue](https://www.fermatsearch.org/factors/faclist.php)

```sh
python3 check_large_window.py 53
python3 verify_window53.py
```

## Remaining bases and valuations

Replaying the residue search with the proved cutoff 2^53 removes 42 further bases in 53,338 states. The full replay now excludes **922 of 1185 bases**, leaving the 263 primes listed in `remaining-at-53.json`. The order restriction 2^(s+1) | w−1 gives **s ≤ 9**. When s ≥ 8, only 7681, 11777, 13313 and 15361 remain. When s = 9, only 13313 and 15361 remain. Here s is the exponent of 2 in the exponent of z in n. The replay verifies both lists directly.

A separate table rules out 42 values of t, the exponent of 2 in the exponent of 2 in n. Each row begins with a known Fermat factor p = k·2^n + 1 and a Proth witness a. Every prime divisor of p divides (a^k)^(2^(n−1))+1 and therefore equals 1 modulo 2^n. Since k < 2^n, the smallest such prime exceeds the square root of p. The witness therefore proves p prime. The Lean theorem `CrossProth.proth` verifies this rule using the smallest prime factor and modular exponentiation. The verifier also checks the defining Fermat congruence. If p is 2 modulo 3 and smaller than z, uniqueness of the binary residue-two supplier rules it out. Otherwise p is an ordinary simple prime and its successor path forces a forbidden or already supplied small divisor. The list contains independently rechecked exclusions, including several inherited from the parent. The input factors come from the [FermatSearch catalogue](https://www.fermatsearch.org/factors/faclist.php).

The native progression sieve found no additional Fermat hits in [2^53,2^56), so **z ≥ 2^56**. Its modular squaring uses Montgomery reduction with 128-bit intermediates; the bound p < 2^60 prevents addition overflow. The interval [2^50,2^53) reproduces both hits of the Python verifier.

```sh
python3 verify_even_bases.py
python3 verify_indices.py
c++ -std=c++17 -O3 window_native.cpp -o window_native
./window_native 50 53
./window_native 53 56
```

The Lean theorem `TwoCoreFermatWindow.only` proves that a prime under 2^42 in the specified Fermat window must equal 167772161 once the progression table is verified. The kernel checked all 349,526 indices in `lean/WindowChecks.lean`. Its theorem `WindowChecks.certified` took 29 minutes and depends only on propositional extensionality.

## Recursive donor bounds at 2^56

With z ≥ 2^56, a second replay excludes 46 of the 263 remaining bases. It visits 32,107 states, leaving **217 of the original 1185 bases**. These exclusions apply to the even-exponent branch above.

Write C(q) = (q+1)/(q−1). A simple prime q can receive at most one donor p, by the factorization of the unitary divisor sum. Assign each nonterminal donor to a single tag dividing p+1. Since p ≥ 2q−1, donor chains increase, and (1+1/p) C(2p−1) = C(p). The full contribution strictly past q is thus at most W₀(q) = C(2q−1), including the case of an empty chain.

To bound one more step, enumerate p = 2iq−1 for 1 ≤ i ≤ N. Retain every candidate passing the necessary residue and primality filters. Its contribution is at most (1+1/p) Wₕ(p). For i > N the entire contribution is at most C(2(N+1)q−1). Take the largest of the bounds for these alternatives, then the smaller of this bound and Wₕ(q). This gives Wₕ₊₁(q) by induction. A composite passing the filters merely enlarges the bound. For tags already present in a search state, intersect this estimate with the eligible donors from the dyadic enumeration. The first group uses depth 2 and N = 24, the second depth 4 and N = 32. Each group records the exact state count for every excluded base.

```sh
python3 verify_chain_bases.py
```

## Kernel checks for the two odd bases

The four conclusions in `lean/OddCrossFinite.lean` check the terminal budgets and the recursive searches for 7933 and 16381. The checker rounds each rational upper budget upward to a multiple of 2^(−128) and verifies the rounded values by integer cross multiplication. An ordinary candidate can be discarded as composite only if its proposed factor divides it exactly and lies strictly between 1 and the candidate. The same rule applies to the precomputed terminal lists. Missing factor hints leave the candidate in the search.

Compared with the earlier exact rational replay, rounding adds one visited state for 16381. The new searches close at 416 and 1,018 states respectively. The Lean file checks both computations. The argument that relates the search states to an arbitrary unitary perfect number uses the abundance and donor inequalities above.

## Fixed Fermat factors and forced orders

The native progression sieve returned no hits in [2^56,2^58). Together with the preceding intervals, this raises the lower bound on z to **2^58**. The separate theorem `CrossWindow.lower` in `lean/WindowResult.lean` joins the fully checked window below 2^42 to the checked successor obstruction there.

At each of the following fourteen indices, a specific prime factor of Fₜ is 2 modulo 3 and larger than w. It must be z. Any other such large prime divisor of n would be simple and its successor would give a second copy of 3 in 2n. The prime factor and its Fermat congruence are checked directly. For every one of the 217 eligible values of w, the verifier then computes the multiplicative order of z modulo w. Since the exponent g is even and w divides z^g+1, this order must be divisible by four. Half of the order, j, divides g with odd quotient. Every divisor of zʲ+1 therefore divides z^g+1.

For each w with admissible order the record gives a prime path to a forbidden small divisor, a square of a simple prime, or two different rows supplying the same simple prime. Some records instead invoke the exact abundance bound with the recorded lower bound on z, which the known value of z satisfies. The computation covers t = 22, 28, 40, 65, 77, 91, 94, 107, 172, 178, 232, 316, 329 and 343. Index 77 was already excluded in the hypotheses. The other thirteen tighten this branch beyond the earlier list of 42. Primality of the Fermat factors is certified by Proth or complete Lucas witnesses. The replay checks all supporting factorizations and modular powers. The starting factors are from the [FermatSearch catalogue](https://www.fermatsearch.org/factors/faclist.php).

```sh
./window_native 56 58
python3 replay_fixed_indices.py
```

At z ≥ 2^58, the depth-two donor bound closes another 20 cases in 24,506 states. The records in `chain-at-58.json` are checked after the earlier exclusions by `verify_chain_bases.py`. This leaves **197 of the original 1,185 possible smaller primes** in the even-exponent branch.

## A square divisor at the multiplicative order

Let j be half the multiplicative order of z modulo w. Since w divides zᵍ+1 and g is even, j is even and g/j is odd. The integer zʲ+1 therefore divides zᵍ+1. Suppose w is 2 modulo 3. Then **w² divides zʲ+1**.

Indeed, N = (zʲ+1)/2 is odd and 1 modulo 3. The odd prime w divides N. If w occurred just once, N/w would be 2 modulo 3. It would have a distinct prime factor q that is 2 modulo 3. The factor q divides n by the unitary identity. It differs from z because it divides zʲ+1, and it differs from 5 because 19+1 already supplies 5. If q were simple, its component q+1 would supply a second 3 in addition to 5+1. Thus q would be a third repeated odd prime, contradicting this branch.

For each fixed Fermat index, the replay checks the assigned residue-two factor z, its primality, the order modulo every candidate w, and the corresponding obstruction. At **38 indices**, all 217 bases in the preceding stage are excluded. The 24 additions to the previous list of 14 are 55, 58, 73, 83, 93, 117, 144, 160, 184, 215, 228, 250, 255, 259, 338, 353, 398, 480, 547, 600, 635, 637, 1082 and 1160. Each index uses the same two-repeated-prime and cross-divisor hypotheses as above. Where an abundance certificate uses 512 as a lower bound on the binary exponent, the branch already gives at least 2²⁰.

```sh
python3 replay_fixed_indices.py paired-index-full.json.gz
```

The Lean kernel verified `CrossOrderLift.lift_at_cross_divisor` in `lean/CrossOrderLift.lean`. The theorem derives the square divisor from the two-prime support, the occupied factors 3 and 5, and divisibility of the even-exponent seed into the unitary product.


The complete congruence search in [2⁵⁸,2⁶⁰) found no permissible Fermat divisor z. The two-repeated-prime branch with an even exponent therefore has z ≥ 2⁶⁰. Reusing the exact depth-two donor bound at this threshold excludes another 18 smaller primes in 14,202 search states. This leaves **179 of the original 1,185 possibilities for w**. Run `./window_native 58 60` for the interval and `python3 verify_chain_bases.py` for the abundance certificates.

Lean checked the 42 Fermat-index exclusions in `lean/IndexChecks.lean`. The common hypotheses are the two-repeated-prime model, z ≥ 2⁵⁰, z ≡ 2 modulo 3 and w ≡ 1 modulo 4. In each row, assuming that the corresponding Fermat number divides 2n yields a contradiction. `lean/IndexAxioms.lean` audits all 42 theorems. They use only propositional extensionality, classical choice and quotient soundness. The imported `PrimeTable`, `Ledger` and `LucasChecks` modules are in the neighboring two-repeated-prime archive.
