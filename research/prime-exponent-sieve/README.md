# Twin primes around 32 · 3ᵏ

The sequence entry gives a common exponent of 4 and proposes that any common exponent is 4 modulo 60. Its discussion of larger exponents in that class is probabilistic. The Lean statement records the residue restriction. The two primes at k = 4 are 2591 and 2593. [OEIS A387201](https://oeis.org/A387201)

Lean verified in Sieve.lean that any common exponent is in one of 16 classes modulo 60. The proof tests divisibility by 5, 7 and 11. Since 3⁶⁰ is 1 modulo each prime, the computation on representatives applies to every exponent. The kernel reported only propext, Classical.choice and Quot.sound.

Adding 41 leaves exactly the eight classes 4, 12, 16, 24, 28, 36, 48 and 52 modulo 60. In particular every common exponent is divisible by four. Since 3⁴ ≡ −1 modulo 41, the divisor can change sides. For each of these eight residues r, Lean proves that the two numbers (32·3ʳ)²−1 and (32·3ʳ⁺⁶⁰)²−1 are coprime. A single prime covering the entire class would divide both, even if it switched between neighbors. Excluding the other seven classes requires a finer split or a different argument.

The independent Python sieve uses all primes from 5 through 9999 for which 3 raised to the indicated period is 1 modulo the prime. From k = 6 onward each neighbor exceeds 9999, so a recorded divisor proves compositeness. Counts include every surviving residue class, whether or not any of its exponents produces twin primes.

| Period | Surviving classes |
|---:|---:|
| 60 | 16 |
| 420 | 102 |
| 2520 | 242 |
| 27720 | 2128 |
| 360360 | 26624 |

For example, the lower neighbors at exponents 6 and 66 are coprime, and so are the upper neighbors. A single fixed divisor of one fixed neighbor therefore cannot cover the full class 6 modulo 60. A covering that subdivides this class remains possible. Run period_sieve.py with Python 3 to reproduce the counts.

## How many primes would a covering require?

For each of the seven surviving classes other than 4, CoverSize.lean gives sixteen exponents of the form r+60t for which the products of the two neighboring integers are pairwise coprime. A factor greater than one can divide at most one of those products. Thus a fixed finite collection of primes that rules out every exponent in even one of these seven classes must contain at least sixteen distinct primes. The theorem permits the divisor to come from either neighbor at each exponent. The Python script reproduces the chosen offsets, and Lean verifies the coprimality certificates and the counting argument independently.
