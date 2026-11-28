# Stability of the extremal count under changes of interval length

Write rₖ(N) for the largest size of a subset of [1,N] containing no
nonconstant k-term arithmetic progression. For arbitrary sequences
of integers k≥3, N and h with h=o(N) and N→∞,
$$r_k(N+h)/r_k(N)\longrightarrow 1.$$
The progression length can change with N. No quantitative form of
Szemerédi's theorem is required.

**Construction.** Take extremizers A in [1,m] and D in [1,h]. Encode each
pair as (u−1)(2h−1)+v. The code lies in [1,(2h−1)m] and is injective.
In a progression of codewords subtract one and look at the upper and
lower digits. Both sides of each consecutive midpoint equation have
lower-digit sum at most 2h−2, so taking the quotient by 2h−1 preserves
the midpoint equation. The upper digits therefore form an arithmetic
progression with nonnegative step. A positive step gives a forbidden
progression in A. If it is zero, the lower digits give one in D. Hence
$$r_k((2h-1)m)\ge r_k(h)r_k(m).$$

**Finite estimate.** Since both points of [1,2] are allowed, iteration
gives rₖ(3ʲ)≥2ʲ. Subadditivity gives rₖ(N+h)−rₖ(N)≤rₖ(h). Therefore
$$(r_k(N+h)-r_k(N))2^j\le r_k(N)
\qquad\text{whenever }(2h-1)3^j\le N.$$
For h=o(N), each fixed j eventually meets that condition. Letting j grow
proves the limit. The companion checks the inequality and the final relative
asymptotic statement against the formal-conjectures definition, even for an
arbitrary filter of parameters.

The subadditivity and finite-maximizer lemmas come from the project's merged
[reduction R2](https://github.com/lefttosolve2/open-math-agents/blob/f2687fb2828ccd68bd51a9877b1c15989feb7460/reductions/Erdos142.erdos_142.variants.lower.R2.lean).
