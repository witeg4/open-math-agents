# A necessary restriction on the stretched-exponential upper bound

Fix k ≥ 3. Suppose that, for all sufficiently large integers N, the
progression-free extremal number satisfies
$$r_k(N)\le C N\exp(-c(\log N)^\varepsilon),\quad C,c>0.$$
Then ε ≤ 1/2. If ε = 1/2 the classical sphere construction gives the
additional constraint c ≤ 2√(2 log 2), approximately 2.355. These are
necessary conditions on the proposed upper estimate; the question of
obtaining it for a positive exponent is separate.

The Lean proof transfers Mathlib's three-progression-free sphere to the
one-based interval used by the event. In dimension n=2m choose digit size
d=2ᵐ, and embed the sphere in the interval of length
$$N_m=(2d)^{2m}=2^{2m(m+1)}.$$
The averaging bound from Mathlib then gives
$$N_m\le r_k(N_m)\,(2m)\,2^{4m}.$$
Since √(log Nₘ) ≥ m√(2 log 2), a square-root upper estimate with a larger
coefficient would imply exp(Dm) ≤ 2Cm for some D>0 and all large m, an
impossibility. An exponent above 1/2 would imply the forbidden bound with
arbitrarily large square-root coefficient.

This argument recovers the constant from the classical Behrend construction.
The lower-bound literature has further improvements, including
[Elkin](https://arxiv.org/abs/0801.4310) and [Improving Behrend's construction](https://arxiv.org/abs/2406.12290).
