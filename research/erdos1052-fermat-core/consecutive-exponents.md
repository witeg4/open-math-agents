# Consecutive binary exponents that require many repeated odd primes

Let σ*(n) be the sum of the unitary divisors of n. For n = ∏ pᵉ, it equals ∏ (1 + pᵉ). A unitary perfect number satisfies σ*(n) = 2n. Write ω₂,odd(n) for the number of odd primes p with p² | n.

**Theorem.** Given positive integers L and k, and any arithmetic progression b modulo d (d ≥ 1), there is a subprogression of positive starts A ≡ b (mod d) with the following property. For every j from 1 to L, every unitary perfect number n with v₂(n) = A + j satisfies ω₂,odd(n) ≥ k.

### An elementary strengthening with prescribed multiplicities

Fix an integer base b ≥ 2, a power e ≥ 1, a lower bound Y, and positive L and k. Inside any prescribed progression of starts there is a subprogression and there are kL distinct primes greater than Y such that, at every offset j, the assigned k prime powers qᵉ divide b^(A+j)+1 for **every** start A in that subprogression. For b=2, each of those odd prime powers consequently divides every unitary perfect number having binary exponent A+j. The same named primes work for every start in the subprogression.

To refine one offset j, choose any current positive start A₀ and put u=A₀+j. Let d denote the current period. It suffices to find a new prime q and an entire progression of odd multipliers h such that h≡1 (mod d) and qᵉ divides (bᵘ)ʰ+1. Then u h−j is a subprogression of valid starts. Previously established divisibilities continue to hold on this subprogression.

Put x=bᵘ. Choose an odd prime s exceeding x+1, d, Y and every prime previously assigned. The integer

    T = (xˢ+1)/(x+1) = x^(s−1) − x^(s−2) + ⋯ − x + 1

is odd and greater than one. It is congruent to s modulo x+1, so it is coprime to x+1. For any prime q dividing T, the order of x modulo q is exactly 2s. Indeed, xˢ≡−1, q is odd, and x≠−1 modulo q. Hence 2s divides q−1 and q>s. In particular s and q are both coprime to 2d.

The Chinese remainder theorem gives an entire progression of h≡1 (mod 2d) divisible by s q^(e−1). These h are odd. Since q divides xˢ+1, raising xˢ to the odd power q^(e−1) raises the guaranteed divisibility to qᵉ. Explicitly, if y=−1+qⁱz with i≥1, the binomial expansion gives y^q≡−1 (mod q^(i+1)). Raising to the remaining odd factor preserves the divisibility. Taking positive h gives the required subprogression. Refine in succession for each of the kL assigned primes. This proves the strengthening using only elementary arithmetic.

**Formal verification for base two.** `FermatBlockRefinement.block` proves the whole progression-existence theorem in Lean for every finite list of offsets, every positive starting point and period, every lower bound on the primes, and every positive power. Include each offset k times in the list to obtain k different assigned primes there. The proof constructs a single refinement of the starting progression, enforces pairwise distinctness of all assigned primes, and certifies divisibility at every member of the refinement. The theorem `FermatUnitaryBlocks.core_blocks` also verifies the unitary-perfect conclusion: every assigned prime power of exponent at least two divides the odd powerful core in any completion on the refined progression. The auxiliary prime and lifting lemmas are in `FermatFreshRoots.lean`. Lean reports only propext, Classical.choice and Quot.sound for the theorem.

**A certificate forcing cubes.** In the accompanying second example, 32 consecutive exponents each force ten specified prime cubes. All 320 primes are distinct and exceed 1,000. The largest is 151,169. Run `python3 fermat_direct_block.py` to verify primality and the two modular identities directly modulo each cube, or add `--build` to regenerate the certificate. The exact period has 12,586 bits.

### A version with prescribed divisors of the shifted primes

The following alternate construction imposes ℓ² | q+1 for predetermined ℓ. It gives the separate 32-by-10 certificate at the end of this note.

### One pair of primes

Suppose q and ℓ are odd primes, q divides 2ᵃ + 1, and ℓ² divides q + 1. Any unitary perfect n with v₂(n) = a ≥ 1 must be divisible by q² or by ℓ². Indeed, the factor 2ᵃ + 1 divides σ*(n) = 2n, so q divides n. If v_q(n) = 1, then q + 1 is itself a factor of σ*(n) and ℓ² divides n. Thus k disjoint pairs {q,ℓ} force k distinct repeated odd primes.

### Choosing a root with a coprime odd period

Fix t ≥ 0 and a positive odd integer W. There are arbitrarily large primes q ≡ −1 (mod W) and positive odd integers s coprime to W with

    2^(2ᵗ s) ≡ −1 (mod q).

For t = 0 choose q ≡ 3 (mod 8), and for t = 1 choose q ≡ 5 (mod 8), in each case imposing q ≡ −1 (mod W) by the Chinese remainder theorem and Dirichlet’s theorem. The supplementary law for the Legendre symbol gives (2/q) = −1. Euler’s criterion gives the assertion with s = (q−1)/2^(t+1). Since q−1 ≡ −2 (mod W) and W is odd, s is coprime to W. [Dirichlet’s theorem, MIT lecture notes](https://math.mit.edu/classes/18.785/2015fa/LectureNotes18.pdf)

For t ≥ 2 let E be the splitting field of X⁴−2 over the rationals, and put α = ⁴√2 > 0. The real field ℚ(α) has degree 4 by Eisenstein, so E = ℚ(α,i) has degree 8. Its Galois group is dihedral of order 8, generated by α ↦ iα fixing i and complex conjugation. The commutator subgroup has order 2, generated by the central automorphism z sending α to −α and fixing i. Its fixed field, the maximal abelian subfield of E, is ℚ(i,√2) = ℚ(ζ₈).

Put C = ℚ(ζ_N) for N = 2^(t+3) W. Since C is abelian and contains ζ₈, E ∩ C = ℚ(ζ₈). Choose the automorphism of C represented by the unit u with

    u ≡ 1 + 2^(t+2) (mod 2^(t+3)),      u ≡ −1 (mod W).

It agrees with z on E ∩ C. By the Galois correspondence for composita this pair extends to an automorphism of EC. The extension is central because its restrictions to both generating fields are central. The Chebotarev density theorem supplies arbitrarily large unramified primes q with this Frobenius. Its restriction to C gives q ≡ u (mod N), hence v₂(q−1) = t+2. At a prime above q its restriction to E gives α^q ≡ −α. Consequently 2^((q−1)/4) = α^(q−1) ≡ −1 (mod q). Take s = (q−1)/2^(t+2). This is odd and coprime to W, as required. [Chebotarev density theorem, MIT lecture notes](https://math.mit.edu/classes/18.785/2015fa/LectureNotes25.pdf)

### Constructing a whole block

Write d = 2ᵉ d₀ with d₀ odd. Fix a positive B ≡ b (mod 2ᵉ) and choose H ≥ e with 2ᴴ > B + L. Impose A ≡ B (mod 2ᴴ) and A ≡ b (mod d₀). Then tⱼ = v₂(B+j) < H is also v₂(A+j) for all starts in this class.

Choose k distinct odd primes ℓ₁,…,ℓₖ. For each offset j and each ℓᵢ, apply the root lemma with t = tⱼ and odd W divisible by ℓᵢ², by d₀, and by all odd periods s chosen earlier. Take q larger than every ℓᵢ and every previously chosen root. The resulting pairs at offset j are disjoint, ℓᵢ² divides q+1, and the new s is coprime to d₀ and to every earlier s. Impose A ≡ −j (mod s) for this pair. All congruences are compatible. The Chinese remainder theorem gives an entire progression of starts, and (A+j)/(2ᵗʲ s) is a positive odd integer on it. Therefore 2^(A+j) ≡ −1 (mod q). The prime-pair observation proves the theorem.

For any fixed bound m, the binary exponents of unitary perfect numbers having at most m repeated odd primes have nowhere dense closure in the profinite integers. Indeed, in any prescribed residue class apply the theorem with L = 1, k = m+1, and start class shifted down by one. The resulting subclass of exponents is open and disjoint from this set and its closure. The construction gives no estimate tending to zero for the natural density.

### A directly checkable block of length 32

The accompanying certificate specifies a 1,484-digit start A and period P. For every h ≥ 0 and each of A+hP+1 through A+hP+32, any completion requires at least ten distinct repeated odd primes. At each offset the ten small endpoints are 3, 5, 7, 11, 13, 17, 19, 23, 29 and 31. The largest of the 320 prime roots is 21,410,177.

Run `python3 verify_fermat_block.py` from this directory. The verifier tests primality by trial division and checks ℓ² | q+1, 2^(A+j) ≡ −1 (mod q), and 2ᴾ ≡ 1 (mod q) directly for every row. It checks all ten pairs at each offset have twenty distinct endpoints. These tests suffice for the entire displayed progression independently of the prime selection theorem. The construction is reproducible with `python3 build_fermat_blocks.py`. The general existence argument above is a paper proof.
