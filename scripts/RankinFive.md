# A cube-root lower bound for progression lengths five and above

For every k ≥ 5 and N ≥ 1, let L=(log₂ N)^(1/3). The pinned Lean development proves
$$r_k(N)\ge \frac{N}{512(1+L)2^{7L}}.$$
It also checks the necessary restrictions on a proposed upper estimate
$C N\exp(-c(\log N)^\varepsilon)$ with fixed positive C and c. One must have
ε ≤ 1/3. At ε=1/3 this construction forces c ≤ 7(log 2)^(2/3).

This is a formalization of the classical Rankin-type lower-bound exponent.
The constants here come from the explicit choice of dimensions and digit
sizes below. For the history and stronger lower bounds see
[Kevin O'Bryant, *Sets of integers that do not contain long arithmetic progressions*](https://arxiv.org/abs/0811.3057).

## Construction

1. In a box of digit vectors, take an integer sphere with many points.
   Encoded in base 4d, with digits in [0,d), this sphere avoids all
   nonconstant quadratic progressions of length five. The third-difference
   equations carry no digits. If their coordinate sequences are quadratic
   and all squared norms are equal, taking the fourth difference of the
   squared norms gives six times the sum of squared second differences.
   Thus all second differences vanish. Similarly the second difference
   forces all first differences to vanish. Write R for the encoded set.
2. Pair each vector x of a second digit box with each r in R. Keep a
   largest class on which ‖x‖²+r is constant. Encode its vectors in base
   2s with digits in [0,s), then add one to obtain a subset of [1,N].
   A five-term progression of encoded integers lifts to a vector
   progression. Its squared norms, and therefore its five associated
   elements of R, are quadratic. Those elements must all be equal.
   The vectors are then on a single sphere, which contains no
   nonconstant three-term arithmetic progression.
3. Use dimension m in each box, inner digit size d=2^(2m), and outer
   digit size s=2^(m²). Counting the pairs yields
   $$N_m\le 2m\,2^{7m}r_k(N_m),\qquad N_m=2^{m^3+m}.$$
   To pass to any shorter interval [1,N], tile [1,Nₘ] by intervals of
   length at most N. For N ≤ Nₘ one gets at least half of the large
   interval's density on [1,N]. Taking the first Nₘ ≥ N proves the
   displayed finite bound.

The project-convention and subadditivity lemmas use the merged reductions
R2 and R2.H1.R1 for the lower variant of Erdős #142. All other analytic
input is in the project's pinned Mathlib. The kernel checked both layers,
the finite and all-N bounds, and the exponent tests.
