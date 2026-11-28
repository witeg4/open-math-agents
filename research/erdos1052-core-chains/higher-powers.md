# The obstruction inside every fixed class of k-full cores

Fix integers k≥2 and L≥1. An integer is k-full if every prime divisor has exponent at least k. Among odd k-full cores c≤X, the fraction with the following property tends to one as X tends to infinity.

There are at least **L distinct odd primes t outside c** such that some exact prime-power component zᵏ of c satisfies t² dividing 1+zᵏ.

Taking k=3 shows that the direct test excludes almost every core even within the first child of the reduction, where all exponents are at least three. Each single outside square already contradicts balance for every binary exponent and every simple support. The result does not provide a uniform bound for each exceptional core.

## Proof

There is a unique representation

    c = uᵏ ∏_{r=1}^{k−1} vᵣ^(k+r),

where the vᵣ are squarefree and pairwise coprime. To obtain it, put a prime of exponent e into vᵣ if e has nonzero remainder r modulo k. Since e≥k+r, the remaining exponent after subtracting k+r is a nonnegative multiple of k. For residue zero put the whole prime power into uᵏ. A prime in a vᵣ may still divide u.

Fix the tuple of vᵣ and write D for its product with the indicated powers. For ε>0 choose distinct primes t₁ through t_L congruent to 1 modulo 2k, none dividing 2D, so large that ∑1/tᵢ<ε. For each t the cyclic group of units modulo t² has order divisible by 2k. Choose x of order 2k; then xᵏ=−1 modulo t². The reciprocal sum of primes z≡x modulo t² outside 2D diverges. For any finite set F of these primes, the density of positive integers u avoiding all z to exact exponent one is ∏_{z∈F}(1−(z−1)/z²), by the Chinese remainder theorem. It follows that almost every u has at least one such z. This holds for each of the finite list of t simultaneously. [Prime number theorem in arithmetic progressions](https://kskedlaya.org/ant/chap-primes-in-ap.html)

For u also indivisible by each t, every chosen z has exponent exactly k in c. Each t lies outside c and has its square dividing 1+zᵏ. The exceptional upper density of u is therefore at most ∑1/t<ε. Since the property only asks for the existence of L primes, making ε arbitrarily small proves the fixed-tuple result.

For bounded tuples, the number of exceptions with c≤X is o(X^(1/k)). The contribution of all other tuples is bounded by X^(1/k) times the corresponding tail of

    ∏_{r=1}^{k−1} ∑_{v≥1} v^(−1−r/k).

This product converges. First let X tend to infinity for bounded tuples, then increase the tuple bound. There are at least (1/2+o(1))X^(1/k) odd k-full integers, counting odd k-th powers alone. Dividing concludes the proof.
