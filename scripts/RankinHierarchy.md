# Rankin’s lower bound for arbitrary progression length

Let rₖ(N) be the largest size of a subset of {1,…,N} containing no nonconstant k-term arithmetic progression. For every pair of integers t ≥ 0 and k > 2ᵗ, there is a positive integer C such that, for every N ≥ 1,

$$
r_k(N)\ \ge\ \frac{N}{2^{C+1}\exp\!\left(C\log 2\, (\log_2 N)^{1/(t+1)}\right)}.
$$

For k = 9 this gives the fourth-root exponent. For k = 17 it gives the fifth-root exponent. The Lean theorem is `RankinBounds.all_lengths`. This formalizes the classical Rankin lower-bound exponent. The asymptotic equivalence requested in Erdős 142 is open. See [O’Bryant’s account of the construction and stronger bounds](https://arxiv.org/abs/0811.3057).

## Proof

1. For a fixed length k and degree D < k, interpolate at the first D+1 positions. The condition that the remaining positions agree with that polynomial is a finite system of rational linear equations. Clear denominators and split each row into positive and negative parts. A base greater than the largest possible sum of digits on either side forces each coordinate to satisfy every equation. The multiplier for the base depends only on k and D.
2. Choose vectors from a box and restrict their squared norms E by requiring E+r=z for some radius r in a smaller set. If the encoded integers follow a polynomial of degree at most D, the coordinates also follow such polynomials. Their reflected squared norms follow a polynomial of degree at most 2D. If the radius set excludes nonconstant progressions of that degree, all sampled norms agree.
3. At more than 2D distinct positions, equality of the norm forces the sum-of-squares polynomial to be constant. Every coordinate polynomial is then bounded on the rationals, so it is constant. Averaging over z gives at least sⁿ |R|/(ns²+M) points when the box has n digits of size s and the radii lie in [0,M).
4. Start with a singleton in an interval of size 2^(2Am). Each layer multiplies the interval logarithm by m and the inverse density by at most (2m+1)·2^(2Am). After t layers the ambient interval has size 2^(2Am^(t+1)), with inverse density at most 2^(Cm). For an arbitrary N, subdivide the first larger constructed interval into blocks of length at most N and use subadditivity of rₖ.

## Checking the files

Use the event’s pinned formal-conjectures checkout and Mathlib dependencies. Copy the three adjacent Lean sources into one temporary directory. For a directory named `src` inside the checkout, run

```sh
lake env lean --root=src -o src/RankinFive.olean src/RankinFive.lean
lake env lean --root=src -o src/RankinPolynomial.olean src/RankinPolynomial.lean
lake env sh -c 'export LEAN_PATH=src:"$LEAN_PATH"; lean --root=src src/RankinBounds.lean'
```

## Necessary exponent in an upper estimate

Suppose that for a fixed k≥2 and positive c,C the eventual upper bound
$$r_k(N)\le C N\exp(-c(\log N)^\varepsilon)$$
holds. Then
$$\varepsilon\le \frac{1}{1+\lfloor\log_2(k-1)\rfloor}.$$
Consequently any choice of positive admissible exponents for all k≥4 tends to zero as k grows, even when the two coefficients and the starting threshold depend arbitrarily on k. This identifies why the order of quantifiers in the event's stretched-exponential step matters. The restriction follows by taking logarithms of the lower and upper estimates and comparing powers.

The Lean file `RankinExponents.lean` contains `exponent_le_log`, `exponent_tendsto_zero` and `no_uniform_exponent`. To check it, compile `RankinBounds.lean` with `-o src/RankinBounds.olean` in the last command above, then invoke Lean with the same search path on `src/RankinExponents.lean`.
