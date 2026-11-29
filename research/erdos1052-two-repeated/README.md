# Two repeated odd primes with the prescribed small divisors

Consider the Erdős #1052 step in which the repeated odd primes are w and z, with 2,100 ≤ w ≤ 24,989, z ≥ 54,525,953, and z ≡ 2 mod 3. The ordinary odd prime divisors below 2,100 are exactly 3, 5, 7, 19, 31, 223 and 607. The step also requires z to divide the Fermat number at index t ≥ 20. Write f for the exponent of w in n.

* If f is odd, **w is one of 3,967, 7,933, 8,191, 16,381 and 19,423**. Every prime divisor of f is at least 37.
* If f is even, **32 divides f**. The certificates cover every one of the 2,445 primes in the entire w interval at each of the four excluded valuations. They use neither the upper abundance window nor an assumption that w occurs to a specified exact exponent.

## The odd case

The simple prime donors 5, 19, 223 and 607 already supply 3, 5, 7 and 19 respectively through their successors. A different prime-power term supplying any of these would force its square into the unitary-divisor sum 2n.

Induct on a prime x in the interval from 2,100 through w such that x+1 divides its own unitary-divisor term. This holds for every simple prime in that interval and for w when f is odd. Every odd prime factor of x+1 is strictly smaller than x. It divides n, differs from w and z, and therefore occurs only once in 2n. A factor below 2,100 has to be 31, 223 or 607 by the four saturated primes above. Every larger factor is simple and by induction is in the displayed five-element list. Hence x+1 divides the fixed integer 2^15 times the product of 31, 223, 607 and those five primes. Trial division throughout the interval gives exactly the five displayed x. The same induction classifies all ordinary primes below w in the interval, including when f is even.

The Lean theorem `TwoCoreBand.odd_band` verifies this classification. Its axiom audit returns `propext`, `Classical.choice` and `Quot.sound`. Compile the three files in the `lean` directory in the order `Band`, `Ledger`, `Forcing`, with `OMAReductions.R_Erdos1052_erdos_1052_R1` available.

For each of these five bases and each odd prime j below 37, `odd-short.json` records an obstruction starting at w^j+1. When j divides the odd exponent f, the quotient f/j is odd, so this seed divides w^f+1. For example, 326011177801 divides 8191^11+1. Its successor is divisible by 17, which is excluded by the small-prime hypotheses. Fifty certificates cover all five bases and all ten odd primes through 31.

## The even case

For h = 1, 2 or 3, suppose f is an odd multiple of 2^h. The integer w^(2^h)+1 then divides w^f+1. Start a path at any odd prime factor of that seed and move from a simple prime p to an odd prime factor of p+1. Every reached prime divides n. The verifier checks that each intermediate prime differs from both repeated primes. A forbidden small prime, a repeated ordinary factor in one term, or two distinct terms supplying the same ordinary prime gives a contradiction. In nine low-layer certificates the seed has two distinct large factors congruent to 2 modulo 3. At most one can be z, and the other's successor would supply a second copy of 3.

At h = 3 and h = 4 some intermediate primes are ruled out as possible values of z by the Fermat hypothesis. The order of 2 modulo z is exactly 2^(t+1), so 2^21 divides z−1. The h = 1 and h = 2 certificates use only the size and residue of z. Prime certificates use complete factorizations of p−1 and witnesses of order p−1. Small leaves are checked by trial division. Each modular hit and every edge is replayed directly.

## Verification

The scripts use the Python standard library and read manifests relative to their own directory.

```sh
python3 verify_band.py
python3 verify_odd_short.py
python3 verify_even.py
python3 verify_higher.py 3
python3 verify_higher.py 4
```

Lean has also checked the general soundness of the five path endings in `lean/Records.lean`. The theorem `TwoCoreRecords.rejects` converts a verified path into a contradiction under the stated number-theoretic hypotheses. The theorem `TwoCorePrimeTable.sound` verifies the Lucas primality table by induction over the candidate prime. The finite records above can already be replayed with Python.

These restrictions leave the upper bound on the exponent of 2 open.

The kernel-checked theorem `TwoCoreOddShort.lower` gives f ≥ 37 for odd f under the five-base and Fermat-seed hypotheses. It verifies every smaller odd prime exponent divisor by a modular prime path. The small-prime part of `PrimeTable.lean` uses the gcd with 317! for inputs from 318 through 100000. A composite in this range has a prime factor at most 316. The table soundness theorem and the odd-exponent bound both passed Lean with the standard three axioms.

The theorem `TwoCoreEvenEnd.finite` in `lean/EvenEnd.lean` now rules out an odd multiple of 2, 4 or 8 for f under the stated Fermat and residue conditions. Lean checked the primality table at all 2,366 indices and the three paths at all 11,445 candidate slots, then checked their use in this theorem. The final theorem depends on propositional extensionality, classical choice and quotient soundness.
