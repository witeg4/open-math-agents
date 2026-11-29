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
