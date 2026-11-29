# Counting the small prime factors of a binary seed

For a positive integer y and a real X ≥ 1 let Ωₓ(y) count the prime factors of y at most X with multiplicity. Write Ω(y) for the total with multiplicity. Suppose n is even and unitary perfect. Write n = 2ᵃ c ∏_{p∈S} p, with c the odd powerful core and S the set of odd primes dividing n exactly once. For every cutoff X,

    Ωₓ(2ᵃ+1) ≤ Ωₓ(c) + #{p∈S : p≤X and p+1 is a power of two}.          (1)

The same inequality holds for any positive divisor D of 2ᵃ+1. In fact the left side can also include the odd part of the unitary divisor sum of c, counted with multiplicity up to X.

**Proof.** Let d(p) be the odd part of p+1. The odd part of the unitary-perfect identity is

    (2ᵃ+1) odd(σ*(c)) ∏_{p∈S} d(p) = c ∏_{p∈S} p.

Apply the additive function Ωₓ. Every p∈S with p≤X contributes one on the right. If d(p)>1, it has a prime factor at most d(p)≤(p+1)/2≤p, which contributes at least one on the left. Cancel these contributions and discard the remaining nonnegative terms. This proves (1) at every cutoff, without selecting paths in the shift graph. Earlier LeftToSolve reductions trace Mersenne leaves to the variable seed and study the number of leaves per ancestor. [Merged ancestor source](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.H2.R3.H1.R3.lean)

**Ordered bound.** List the prime factors of D in increasing order with repetitions and remove its first Ω(c) entries, or all entries if it has fewer. Let m be the number left. The i-th remaining factor is at least the i-th smallest terminal Mersenne prime in S. To see this, take X to be that factor in (1): at least i terminal primes of S must be at most X. Writing those first m terminals as 2^kᵢ−1, their exponents kᵢ are strictly increasing primes. Thus

    D ≥ ∏ᵢ (2^kᵢ−1) > 2^(Σᵢ kᵢ − 1)        (m≥1).

Indeed the product of the terms (1−2^(−kᵢ)) is at least 1−Σᵢ 2^(−kᵢ) > 1/2. Since k₁≥2 and kᵢ≥2i−1 for i≥2, their sum is at least m²+1.

**Fermat factors.** Take t=v₂(a). Then Fₜ=2^(2ᵗ)+1 divides 2ᵃ+1, because a/2ᵗ is odd. For m=max(0,Ω(Fₜ)−Ω(c)), the preceding argument gives

    m² ≤ 2ᵗ,            Σᵢ kᵢ ≤ 2ᵗ+1.

In particular Ω(Fₜ) ≤ Ω(c)+⌊√(2ᵗ)⌋. The bound counts multiplicities. Keeping all prime exponents in the sum, the prime number theorem gives m = O(2^(t/2)/√t) as t tends to infinity, from Σᵢ₌₁ᵐ pᵢ ≫ m² log m. These necessary bounds allow growth with t. The desk's target is a bound depending only on c.

### Branching consumes the same allowance

There is a stronger count for descendants of the chosen seed D. Start with U=D and the full set S. The residual divisibility is

    U ∏_{p∈S} d(p) | c ∏_{p∈S} p.

When p∈S divides U and d(p)>1, write U=pv, replace U by v d(p), and erase p from S. Cancel p on the two sides to recover the same residual divisibility for the updated state. U decreases since d(p)≤(p+1)/2<p. Its factor count increases by exactly Ω(d(p))−1. Repeat in descending prime order. At every stage the proof of (1) applies directly to the residual divisibility, the new integer is at most D, and the remaining terminal primes are a subset of the original terminal primes.

Consequently, for D=Fₜ one has

    Ω(Fₜ) + Σ over expanded p of (Ω(d(p))−1) ≤ Ω(c) + K(t),

where K(t) is any upper bound for the number of distinct Mersenne exponents with sum at most 2ᵗ+1, including every numerical bound in the table below. This inequality holds even for a partial sequence of expansions. Indeed the left side is exactly the multiplicity of the resulting U, to which the ordered bound applies since U≤Fₜ.

In the active problem a branching grandchild arises when a simple Fermat root q has prime half h=(q+1)/2∈S and z=d(h) has at least two distinct prime factors. Processing q introduces h, and processing h charges at least one additional unit. The halves are distinct for distinct q, and h<q guarantees the descending order processes q first. All such q were already counted in Ω(Fₜ). Thus twice the number of these branching roots is at most Ω(c)+K(t). The same argument charges Ω(z)−1 for each individual grandchild.

The generic Lean theorem `FermatSeedRanks.cutoff` proves (1) under the residual divisibility hypotheses. The checked `FermatExpansion.expand` proves the residual balance, the bound on the new integer and the exact change in multiplicity for each expansion. The Lean theorem `FermatSeedCompletion.seed_rank` specializes the cutoff to the unitary-perfect identity. The checked `FermatRootEnvelope.envelope` bounds the distinct factors of any D<2^(N+1) by Ω at cutoff 2ᴴ of c, plus H+⌊N/H⌋, whenever the cutoff inequality holds. The ordered-product argument gives the stronger bounds on K(t).

**Finite improvements.** A Mersenne prime 2ᵖ−1 has prime exponent p. We can sharpen the exponent sum by removing candidates proven composite. The script `mersenne_rank_envelope.py` checks the prime exponents up to 4,096. For each it either finds a proper divisor of 2ᵖ−1 or evaluates the Lucas–Lehmer recurrence. Beyond the cutoff the calculation retains every prime exponent, so it makes no assumption about undiscovered Mersenne primes.

| Fermat index t | Upper bound for Ω(Fₜ)−Ω(c) |
|---:|---:|
| 5 | 5 |
| 8 | 10 |
| 10 | 13 |
| 11 | 14 |
| 12 | 15 |
| 13 | 17 |
| 15 | 23 |
| 19 | 130 |
| 25 | 2,302 |

Using GIMPS’s independently published, verified first 51 Mersenne primes sharpens the same sum test at larger indices. At t=19 the first 30 exponents sum to 488,247, and the next exponent is 216,091, so at most 30 factors remain after the core allowance. The corresponding upper bounds are 21 at t=15, 39 at t=25, 40 at t=26, 43 at t=27, 46 at t=28, and 50 at t=29. At t=29 the first 50 exponents sum to 497,634,869, and the next is 82,589,933. GIMPS reports that every exponent below that last prime exponent has been verified. [GIMPS prime table](https://www.mersenne.org/primes/) · [Verification milestones](https://www.mersenne.org/report_milestones/)

For completeness, only necessity in the Lucas–Lehmer test is used. For odd prime p and prime M=2ᵖ−1, quadratic reciprocity gives (3/M)=−1 and (2/M)=1 since M≡7 (mod 24). In the quadratic extension of the field with M elements, let v²=3 and α=2+v, so α⁻¹=2−v. Frobenius sends v to −v. Since α=(1+v)²/2, we get α^((M+1)/2)=(−2)/2=−1. Therefore α^(2^(p−2)) has square −1, and its sum with its inverse vanishes. Starting at 4=α+α⁻¹, the recurrence x↦x²−2 computes these sums for successive doubled exponents. A nonzero last residue proves compositeness. The separate exponent 2 is retained.

The Lean theorem `FermatCompletionEnvelope.index_bound` gives the adjustable bound directly from the unitary-perfect balance. The files `FermatPackedBounds.lean`, `FermatGraphPacking.lean` and `FermatPackedPrimes.lean` certify the lower bounds of five distinct core primes at index 12 and three at index 19 from that same balance.

For any finite target T, mark each prime from which T is reachable by repeatedly passing to an odd prime divisor of p+1. Write Wₓ(n) for the total multiplicity of marked prime factors of n up to X. Then Wₓ(D) ≤ Wₓ(c) + |S ∩ T| for every divisor D of the seed. To see this, apply Wₓ to the residual divisibility D·∏d(p) | c·∏p, where d(p) is the odd part of p+1. Each marked p in S of size at most X outside T contributes at least one marked child to d(p). That child is at most p and is counted at the same cutoff. Only members of S in T can contribute an unmatched unit. The generic divisibility argument is checked in `FermatBasin.lean`.

For T={3}, all 86 recorded Fermat prime factors reach 3. The numbers whose shortest path has length 0, 1, 2, 3, or 4 are respectively 1, 53, 18, 12, and 2. For example, 74201307460556292097 leads to 1567903, then 3769, then 5, then 3. A bound uniform in the Fermat index on the number of factors avoiding 3 would suffice to bound the total number of distinct factors of the Fermat seed in a completion with fixed core. Such a uniform bound remains open.
