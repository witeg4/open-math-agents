# Primitive ternary prime divisors in the single-repeat branch of Erdős 1052

Consider a unitary perfect number n whose only repeated odd prime is 3. Write e for the exponent of 3 in n. If j divides e with odd quotient, every odd prime divisor of 3^j+1 occurs exactly once in the seed and in n. Indeed, 3^j+1 divides 3^e+1, and the latter is a factor of the unitary divisor sum 2n. The prime 3 does not divide its own seed.

## The first hit and its companions

Suppose the largest prime P of n divides 3^e+1. Let j be its first positive hit of −1, so the order of 3 modulo P is 2j. For P≥5 we have j>1. Put F=Φ_(2j)(3) and let B be its odd part. If an odd prime q divides 3^j+1 and j, lifting the exponent forces q² into the seed. This is impossible. Consequently every odd prime of F has exact order 2j, and B is squarefree. The cyclotomic value F is 1 modulo 3, and it is odd except at a power-of-two index. In the exceptional case F=3^j+1 and B is 5 modulo 9.

* If B=P then 9 does not divide P+1. The lower bound for the cyclotomic value gives 2^φ(2j)<2P.
* Otherwise B has another prime q<P of the same order. If P and B have different residues modulo 3, one can choose q to be 2 modulo 3. When both q and P are 2 modulo 3, their difference is a multiple of 12j. For j=134 the primes 269 and 1,877 attain the spacing 1,608 for general primitive primes.
* If j is odd, every odd prime dividing the entire ternary seed is 1 modulo 3. Its successor contributes zero to the three-adic budget. In general, if B has h prime divisors then 2^φ(2j)<2P^h.

These results narrow the uniform first-hit question. Both the single-prime and multiple-prime families still require bounds on j.

## Certified exponent exclusions

For every odd ordinary prime r≥5 in n, its successor r+1 divides the unitary divisor sum. If t≥5 is a prime dividing r+1, it too must occur in n. A path begins at a prime of 3^j+1 and repeatedly selects such a successor factor. Two distinct donors that both supply t, or one donor that supplies t², force a second copy of t into 2n. This contradicts the single-repeat hypothesis. The seed itself counts as one donor. For example, 3^802+1 is divisible by 182,857 and 13² divides 182,858. Thus every odd multiple of 802 is excluded.

The prime search through one million produced **6,404** certificates minimal under taking odd multiples within this search. They exclude **69,316 of the first 100,000 exponents**, including all odd multiples of each certified index beyond that range. There are 6,223 certificate indices above 800. Independent path verification uses exact trial primality tests, modular exponentiation and integer division. The remaining 30,684 indices are unresolved by this finite search.

The infinite union has **natural density at least 65.8464%**. Condition first on the exponent of two, then on capped valuations at 3, 5, 7, 11, 13, 17, 19 and 23 in the odd part. In each bin retain exclusions that require at most one further prime-power divisor. Divisibility at the remaining distinct primes is independent by the Chinese remainder theorem. One program rounds surviving probabilities upward at every operation. The independent audit counts residue classes over exact common denominators and obtains 0.658464678789217 rounded down to 15 places. The calculation applies to arbitrarily large exponents.

The larger run tested first-hit indices up to one million and ordinary primes up to five million. It found 38,704 certificates whose odd multiples rule out 716,795 of those indices. Of its minimal indices, 38,509 exceed 800. The same CRT calculation gives a lower natural-density bound of **69.4171%** for their infinite union. Replay the larger artifact by replacing `sieve-100k.json` with `sieve-million.json.gz` in the verification commands. To regenerate it, add `--maximum 1000000 --prime-limit 5000000` to the generation command.

Separate dyadic searches certify exclusions of all exponents with certain fixed two-adic valuations. For a candidate q dividing 3^(2^k)+1, each prime factor has order 2^(k+1). Any odd candidate greater than 3 and smaller than (2^(k+1)+1)^2 is therefore prime. This verifies very large roots without factoring q−1. The early and wide searches use separate Lucas certificates where needed. In particular **each valuation from 3 through 11** is excluded. The high-valuation certificates reach 435.

Combining the million-exponent manifest with all 32 verified dyadic valuation classes excludes **735,454 of the first million exponents**. The combined infinite union has lower natural density **at least 71.4256%**. In each entirely excluded valuation class the conditional density is one. In all other classes the CRT calculation above supplies the lower bound.

## Interaction between the binary and ternary seeds

Write `a` and `e` for the exponents of 2 and 3 in the unitary-perfect integer. Start one collection of paths at the ordinary prime divisors of `2^a+1` and one at those of `3^e+1`. In either collection an edge leads from a prime `p` to any prime at least 5 dividing `p+1`. The collections are disjoint. If two paths meet, trace them back through any common predecessor until two different donors supply the same ordinary prime. Their two terms in the unitary divisor sum force its square to divide `2n`.

For example, all pairs with `a ≡ 6 mod 12` and `e ≡ 4 mod 8` are excluded. The two seeds supply 13 and 41, whose successors 14 and 42 both supply 7. Another excluded rectangle consists of odd multiples of 173 paired with odd multiples of 5. The seeds supply 4,153 and 61, whose successors both supply 31.

With both exponents between 1 and 10,000 and root primes through one million, 3,291 binary exponents and 2,923 ternary exponents pass the separate tests. Of their 9,619,593 pairs, **1,788,309** have a cross-seed obstruction. Directly shared seed primes account for 191,202 of these. Following successors adds **1,597,107** pairs. The remaining 7,831,284 pairs are unresolved by these tests. One program computes a prime graph for each exponent, and a separate implementation reproduces the totals by propagating exponent bitsets down the graph.

A separate periodic calculation uses only prime hits whose order divides `2^12·3^3·5^2·7·11·13`. The single-seed tests in that calculation exclude 60.4713% of all ordered pairs. Mixed collisions give an additional **4.4177 percentage points** for this fixed period and set of tests. Densities here refer to ordered pairs of exponents. The earlier one-dimensional density concerns the ternary exponent alone.

## Formal verification

The Lean theorem `TernaryHeightCertificates.exclusions` proves all 32 dyadic exclusions. Its hypotheses say that 3 is the unique repeated odd prime and its exponent is an odd multiple of the indicated power of two. The axiom audit returns `propext`, `Classical.choice`, and `Quot.sound`. The general mixed-path theorem `MixedSeedPaths.disjoint` and both explicit rectangles in `MixedExamples.lean` have the same axiom audit. The proof includes the path argument, modular exponentiation checks, and primality certificates for the 112 primes used in the calculation and its recursive checks.

We used Lean 4.33.1 and formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the LeftToSolve module `OMAReductions.R_Erdos1052_erdos_1052_R1` built. From the `lean` directory, add the current directory and that project's library paths to `LEAN_PATH`, then run:

```sh
for module in Hit LucasChecks DyadicPrime PathSound HeightPrimesFast HeightsFast MixedPaths MixedExamples; do
  lean -R . -o "$module.olean" "$module.lean" || exit 1
done
```

## Reproduction

The Python checks use the standard library. Run from this directory.

```sh
python3 check_census.py
python3 verify_sieve.py sieve-100k.json
python3 density.py sieve-100k.json
python3 audit_density.py sieve-100k.json
python3 verify_heights.py dyadic.json dyadic500.json
python3 verify_early.py small-dyadic.json
python3 verify_early.py wide.json
python3 combined.py
python3 mixed_search.py
python3 audit_mixed.py
python3 mixed_density.py
```

To regenerate the main manifest, run `python3 seed_sieve.py replay.json` and compare it to `sieve-100k.json`. The exponent scan includes a certificate at index 128 for valuation seven. The prime test for the early and wide manifests verifies the full factorization of p−1 and an element of order p−1. An absent obstruction in any manifest records the extent of that search.
