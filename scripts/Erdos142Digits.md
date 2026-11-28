# High-density sets avoiding long progressions

Let rₖ(N) be the largest cardinality of a subset of [1,N] that contains no
nonconstant k-term arithmetic progression. As k tends to infinity, if
log N = o(k log k) and N ≥ 1, then rₖ(N) is asymptotic to N.

For a finite bound, choose a prime p ≤ k and an integer m ≥ 0 with N ≤ pᵐ.
Then
$$N(p-1)^m\le r_k(N)p^m,\qquad (N-r_k(N))p\le mN.$$
These estimates also give a finite example at a larger scale: for k ≥ 4
and N ≤ ⌊k/2⌋^⌊k/4⌋ one can retain at least half of [1,N].

**Proof.** At each of the first m positions in base p, delete all remaining
numbers with the least frequent digit at that position. Each deletion
retains a fraction of at least (p−1)/p and costs at most N/p points.
Inductively, a surviving p-term progression has step divisible by p to the
number of processed positions. For the induction step write d=pʲs. If p
does not divide s, the digits at position j across the progression run
through all residues modulo p, including the deleted one. After m positions,
a positive surviving step would be at least pᵐ and cannot fit into [1,N].
Every k-term progression includes a p-term progression.

Bertrand's postulate gives k/2 < p ≤ k for every k ≥ 3. Using
m=⌊logₚ N⌋+1 gives the explicit estimate
$$0\le 1-r_k(N)/N\le 2/k+4\log N/(k\log k)$$
for N ≥ 1. This proves the asymptotic assertion. It tests the dependence
on k in density bounds: for example, k=⌈log N⌉ already allows density tending
to one. The file also proves the digit-extraction lemma on any finite set of
natural numbers.

Base-p digit constructions for long progressions have a history going back
to Szekeres. For the fixed omitted digit construction and its context see
[Three-color van der Waerden numbers grow super-exponentially](https://arxiv.org/abs/2606.02541).

## At the scale log N comparable to k log k

Write D=r_k(N)/N. Keeping the digit retention multiplicative gives, for every prime p≤k and N≥1,
$$D\ge \exp\!\left(-\frac{\log N/\log p+1}{p-1}\right).$$
Bertrand's postulate gives the same expression with k/2 in place of p for all k≥4.

Thus if k tends to infinity and log N/(k log k) tends to a finite rate L, the density has lower limit at least exp(-2L). For prime progression lengths the lower limit is at least exp(-L). Both estimates apply along arbitrary sequences of positive interval sizes. These are one-sided density estimates. The proof is in `ProgressionCritical.lean`, which imports the adjacent `Erdos142Digits.lean`. Compile the latter first and include its object directory in the Lean search path.
