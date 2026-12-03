# A203529 and complementary residues among nonprimes

Let X be the nth positive nonprime, counting 1, and fix an odd prime power q = p^r. Let P count pairs of distinct nonprimes i < j ≤ X with q dividing i+j. Let L be the sum of floor(k/q) for 0 ≤ k < n. The [assigned step](https://lefttosolve.com/p/oeis-a203529.R1.H2) asks whether P ≥ L for every eligible n and q.

**Result.** P ≥ L for every n and every q ≤ 1,200 whose prime base p is odd and at most 199. This covers 62 prime powers. Also, for each fixed odd prime power, P ≥ L for all sufficiently large n. The proofs use a published prime-counting bound and the finite computation below. They do not settle all n and q simultaneously.

## Counting identities

Let Cᵢ count the nonprimes in residue class i modulo q, let S = Σ Cᵢ C₋ᵢ, and put v = n mod q. Then 2P = S − C₀, since 0 is the only self-opposite class. Summing the arithmetic progression for L gives 2L = n²/q − n + v(q−v)/q.

Split the residues into the a = φ(q) units and the b = q/p nonunits. Negation permutes each population. Let U and D be their respective mean nonprime counts, and let R and T bound the ranges of counts within them. Then

    S − n²/q ≥ (ab/q)(D−U)² − a R²/4 − b T²/4.

Indeed, in a population with mean μ and range R, the product (Cᵢ−μ)(C₋ᵢ−μ) is at least −R²/4. Four times the product equals (Cᵢ+C₋ᵢ−2μ)²−(Cᵢ−C₋ᵢ)². Sum and use the fact that both coordinates have mean μ. The remaining identity is aU²+bD²−(aU+bD)²/q = (ab/q)(D−U)².

## A uniform explicit range

Take X ≥ 72,000,000 and q ≤ 1,200. Thus X ≥ 50q². Write H = X/(φ(q) log X) and δ = 5/(2 log X). In each unit class the number of primes up to X lies between H and (1+δ)H by Bennett, Martin, O’Bryant and Rechnitzer, Corollary 1.6. In all nonunit classes together the only possible prime is p. Counts of all integers 1 through X differ by at most one between residue classes. It follows that D−U ≥ H−3, R ≤ 1+δH and T ≤ 2. [Published bound](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf)

We have H ≥ 3,000 because x/log x is increasing here, φ(q) ≤ 1,200, and log(72,000,000) < 19. Also log X > 18, so R ≤ 7H/50. Use b/q = 1/p, b ≤ a, and the elementary inequality

    (7H/50)²/4 + 1 ≤ (H−3)²/p      (H ≥ 3,000, 3 ≤ p ≤ 199).

The counting bound now gives S ≥ n²/q. Finally n−C₀ ≥ floor(X/2)−1−floor(X/q) ≥ q/4: all positive even integers except 2 are nonprime, and at most floor(X/q) of them are divisible by q. Thus n−C₀ ≥ v(q−v)/q and the two identities imply P ≥ L.

Below 72,000,000, the verifier uses a sieve of Eratosthenes and checks every nonprime prefix for each of the 62 powers. Appending a nonprime whose residue is i adds exactly the previous count in residue −i to P, and floor(n/q) to L, where n is the old length. There were 4,201,823,142 prefix/modulus checks and zero violations. The checked surplus and accumulators use signed 64-bit arithmetic. Reproduce the computation with `c++ -O3 -std=c++17 verify.cpp -o /tmp/nonprime-pairs && /tmp/nonprime-pairs`.

## Every fixed odd prime power

Let π(X) count primes up to X. For fixed q and X tending to infinity, the prime number theorem in arithmetic progressions gives π(X;q,i) = π(X)/φ(q) + o(π(X)) in each unit class. In each nonunit class there are at most one prime and X/q+O(1) integers. Consequently D−U = π(X)/φ(q) + o(π(X)). Centered deviations within each population are o(π(X)). Expanding S around these population means gives

    P − L ∼ π(X)² / (2q(p−1)).

Here the diagonal term and the linear terms in the floor sum are O(X), which is o(π(X)²). This positive surplus proves the assertion eventually for every fixed q. The threshold in this asymptotic argument may depend on q. The fixed-modulus prime number theorem used here also follows from Theorem 1.3 of the cited paper.
