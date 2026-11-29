# The three repeated odd primes in the 65537² branch

Write W = 65537, a = v₂(n), e = v_W(n), and S for the set of repeated odd prime factors of a unitary-perfect n. This computation concerns the LeftToSolve branch with a = 16 modulo 32, W² dividing n, 8192 not dividing e, and exactly three elements in S. The parent supplies the two abundance inequalities and the simple primes below 2100. Those odd primes are 3, 5, 7, 19, 31, 223 and 607. The respective components of 5, 19, 223 and 607 already supply 3, 5, 7 and 19. Any further prime congruent to 2 modulo 3 that divides n must be repeated, since its simple component would use 3 again.

Put k = v₂(e). The parent’s seed and successor tests leave seven possible k. At k = 4, 8, 11 and 12 the odd half of W^(2^k)+1 is 1 modulo 3 and contains a known prime p that is 2 modulo 3 exactly once. The quotient by p therefore has another prime s that is 2 modulo 3. Every odd prime divisor of this seed is 1 modulo 2^(k+1). Exact modular squaring over that progression up to 94465 excludes every possible s there. Both p and s exceed 94465. With only W, p and s repeated, their lower abundance product is at most (1+5/W)(1+5/94465)², less than the required 5001/5000.

In the remaining rows, write S = {W,r,y}. The parent’s divisor paths force r. Solving both rational product inequalities for y gives the following integer intervals.

| k | r | y | Prime choices for y | Required divisor of vᵣ(n) |
|---:|---:|---|---:|---:|
| 7 | 14379237889 | 3310–40421 | 3771 | 16 |
| 9 | 70657 | 3472–94465 | 8622 | 32 |
| 10 | 341114881 | 3310–40425 | 3772 | 16 |
| 10 | 170557441 | 3310–40430 | 3774 | 64 |

These are 19,939 profiles on 8,644 distinct possible third primes. The exponent restrictions come from prime factors of r^(2^h)+1 for small h. In the last row at h=4 the odd half of the seed contains 20129, a residue-two prime, just once. A second residue-two prime would be needed; W does not divide that seed. In the third row at h=0 the successor 170557441 would itself have to be repeated since 11 divides its successor.

## Who supplies W

If W divides a, then X = 2^(16W)+1 divides 2ᵃ+1. The valuation of X at W is exactly two. The odd number X/W² is 2 modulo 3, so it has a residue-two prime divisor s distinct from W. The order of 2 modulo s divides 32W. If the order divides 32, then 2^(16W) agrees with 2^16 modulo s, forcing s to divide W. Consequently W divides the order and hence s−1. Such a prime exceeds 94465 because W+1 is composite. This gives a further repeated prime outside S. Thus W does not divide a, and lifting the exponent gives v_W(2ᵃ+1)=1.

For each of the 8,644 possible y, the order of y modulo W exceeds four and y^65536 differs from 1 modulo W². If W divided the y-component, let j be half this order. Then j is even, the exponent of y is an odd multiple of j, and W occurs just once in yʲ+1. Its odd half is 1 modulo 3, so another residue-two prime would divide the seed. That prime could not equal y or the residue-one r, and 5 has already been supplied by 19.

For r the half-orders modulo W are 2^12, 2^15, 2^13 and 2^15 in table order. In each case W occurs once in the seed. A second residue-two divisor would have to be y. The replay excludes every eligible residue-two integer up to 94465 on the required order progression. W itself also cannot supply W. The simple odd primes therefore supply exactly e−1 copies of W, counted with multiplicity in their components p+1. The three possible k give lower bounds of 127, 511 and 1023 respectively.

## The binary exponent

Write u = a/16, an odd integer at least 3. For every odd prime l dividing u, X = 2^(16l)+1 divides 2ᵃ+1. The replay checks **216 forbidden prime divisors of u**, including every odd prime below 193. Consequently **a ≥ 3088**.

For 143 multipliers, the certificate gives a divisor d of N = X/W. W does not divide N. Both d and N/d are 2 modulo 3 and they are coprime. Each has a residue-two prime factor, and these factors differ. Neither is W. Both divide the binary component, where 5 cannot occur. The support has room for only one such prime, y. This test needs only exact modular arithmetic and gcd.

For the other 73 multipliers the certificate gives a path. Its first prime divides X. Each intermediate prime exceeds 94465 and differs from every named r, so it must be simple. Its successor therefore divides 2n. The last prime is either absent below 2100 or has already been supplied by a different component. The replay proves primality by trial division or by a complete Lucas certificate. Some candidate divisors came from FactorDB and the rest from sieving the order progression. The replay checks them independently.

Run `python3 replay.py` from this directory. The uniform upper bound on a remains open.

## The exponent of y

An even exponent of y is divisible by **16**. For h = 1, 2 and 3, the seed y^(2^h)+1 would divide the y-component if the exponent had valuation h at 2. Every one of the 19,939 profiles has an obstruction at each h. Often an odd residue-two divisor of the seed suffices. W is already excluded from this row, 5 is occupied, r is residue-one, and y cannot divide its own seed. The remaining certificates start with a prime divisor of the seed, follow simple successors, and end at an absent, saturated, or impossible residue-two prime. The replay checks every edge and re-proves primality by trial division or Lucas certificates. For h = 1 the complete divisor trees are small enough for direct trial division.

If y has odd exponent, its seed y+1 leaves only 3967, 7933, 8191, 16381, 19423 and 37633, together with 63463 and 63487 when r=70657. Exact abundance bounds eliminate 3967 and 37633 in every row, and both extra possibilities in the 70657 row. This leaves **7933, 8191, 16381 and 19423** as the only candidates for an odd exponent of y.

The abundance replay uses the simple-prime weight C(p)=(p+1)/(p−1), as in the two-repeated-prime calculation. The seed y+1 consumes its simple prime divisors. Their successors are processed recursively. Removing all these components leaves the unspent simple factors among 31, 223 and 607. A terminal prime p then has p+1 equal to a power of two times a product of powers of W, r and y. For p+1 up to 2^72 the code enumerates every possibility. The omitted sum of 2/(p+1) is bounded by the full geometric sum over those four exponents minus the enumerated terms. Its reciprocal product bound follows from ∏(1−u) ≥ 1−∑u for nonnegative u of sum less than one.

For a nonterminal prime, assign its contribution to the smallest available ordinary prime q dividing p+1. A chain from q to its larger simple donors contributes at most C(p), using (1+1/p)C(2p−1)=C(p). The code tests the first sixteen candidates p=2iq−1 and looks ahead through four dyadic intervals. Beyond these intervals any unprocessed ordinary divisor of p+1 is at least the current cutoff. The ten contradictions close in 79 search states with exact rational arithmetic.

```sh
python3 verify_third.py
python3 odd_abundance.py
```

For each of the four surviving odd y, the exponent of y has no odd prime divisor below 53. If l divided that exponent, yˡ+1 would divide the y-component. The 56 certificates covering all prime multipliers below 53 give either an odd residue-two divisor or a simple-prime path to a forbidden or occupied prime. Run `python3 verify_odd_multipliers.py` to check them. The same file verifies 55 additional exclusions through 127, with recursive Lucas certificates for the larger primes on the paths.

## A restriction for larger supports

The 143 coprime-divisor witnesses apply before imposing |S|=3. Let L consist of those witness primes l dividing a/16. Each l forces two distinct repeated residue-two primes from (2^(16l)+1)/W. Both differ from W. The pairs for distinct l are disjoint. Indeed, if an odd prime q divides both 65536ˡ+1 and 65536ᵐ+1 for coprime odd l and m, the order of 65536² modulo q divides gcd(l,m)=1. Its square is therefore 1, and its lth power being −1 forces 65536 itself to be −1 modulo q. Hence q=W.

Consequently |S| ≥ 1+2|L|. The 44-prime support cap allows **at most 21** of these 143 primes to divide a/16, including in the four-or-more branch. The Lean kernel checked the coprime-divisor lemma in `lean/BinaryCuts.lean`, the order and disjoint counting argument in `lean/ManyBinary.lean`, and the binary row's single W in the three-prime case in `lean/BinaryIsolation.lean`. These import the elementary residue lemmas in `lean/Paired.lean`.

The donor test in `lean/MinimalSeed.lean` proves that if both b^e and b^(2^k) are −1 modulo W, then e is an odd multiple of 2^k. The smaller seed therefore divides the component. When W is its only possible odd residue-two prime and 2^k is even, `lean/EvenComponent.lean` shows W² must divide it. A modular calculation modulo W² can rule out that donor.

The remaining binary witnesses also constrain larger supports. One path starts with the absent prime 193 and forbids 3 from dividing a/16. Each of the other 72 paths must contain a repeated prime before its final vertex. Otherwise all preceding primes are simple, so propagation along their successors reaches the forbidden or occupied endpoint. These 72 paths have 77 intermediate vertices in total. The vertices are all 1 modulo 3, pairwise distinct across paths, and outside W and the eight named primes. The two-prime witnesses use primes that are 2 modulo 3. Direct modular checks also exclude every named prime from every one of the 143 paired binary seeds. The parent supplies both W and a named repeated prime. If t of the paired multipliers and s of the path multipliers divide a/16, **2 + 2t + s ≤ |S| ≤ 44**. The counting lemma is in `lean/WeightedBinary.lean`.

For m=|S| and a named repeated prime r, remove the W and r terms from the upper product bound, leaving C=(2101/2097)(W−m−2)/(W+1)·(r−m−2)/(r+1). Each other repeated prime is at least the ceiling of ((m+2)C+1)/(C−1), since every unused factor is greater than one. With m=44 this gives at least 39,576 in every case and 89,911 when r=70,657. Any smaller forced prime outside W and r is simple. Its successors can therefore be checked for absent or occupied divisors. Across all possible support sizes, **3, 7 and 43 are excluded divisors of a/16**. For example, 2753 divides 65536^43+1. It lies below the smallest possible threshold of 3310, and its successor 2754 demands the already occupied prime 3. When m=44 the same computation excludes 16 divisors uniformly across the eight named primes, including the composite divisors 95, 185 and 565. Run `python3 support_budget.py` to replay the certificates and the size-dependent exclusions.

The smallest repeated prime outside W and r also has a finite upper bound at every support size. If all m−2 remaining primes are at least u, the lower abundance product is at most (1+5/W)(1+5/r)(1+5/u)^(m−2). Exact rational comparison gives a universal upper bound of **3,967,633** on the smallest such prime. The worst envelope uses m=44 and r=70,657. At m=3 the corresponding upper bound is 94,465. Lean checked the general inequalities in `lean/SupportFloor.lean` and `lean/SupportUpper.lean`.

**31 cannot divide a/16 at any support size.** The seven distinct prime divisors of 65536³¹+1 include W. Five of the six others have successors divisible, in increasing order of the primes, by 13, 3, 37, 61 and 3. An odd exponent would send that divisor into the product defining 2n. The primes 13, 37 and 61 are absent, and 3 has already been supplied by 5. All five exponents must therefore be even. For the sixth prime p, either its exponent is even or p+1 supplies 1,256,731,051, whose successor demands the absent prime 17. Either possibility contributes another repeated prime. These six contributions are distinct from W and all eight named primes. Consequently the support would contain at least eight primes, including 5953 and W. At cardinality eight their two abundance factors already exceed 2101/2097. Larger cardinalities only increase the factors. Run `python3 verify_binary31.py` for the full factorization, recursive Lucas certificates and exact comparison.

For the official three-prime reduction, `lean/AdapterFast.lean` joins the cardinality, valuation, interval and multiplicity lemmas. `lean/CheckProfile.lean` prints its axiom dependencies. The pinned Lean kernel accepted both this modular proof and the complete single-file submission, using propext, Classical.choice and Quot.sound. To replay the modular proof, build the original parent reduction in the pinned formal-conjectures checkout, put this directory on LEAN_PATH, and compile Cardinality, Paired, Envelope, Bridge, EvenComponent, Classes, Intervals, Powers, AdapterFast and CheckProfile in that order.

## The exponent class 16 modulo 32

If the exponent of y is 16 modulo 32, the factor y¹⁶+1 divides its full unitary component. Exact divisor and successor certificates exclude **17,797 of the 19,939 profiles** in this class. The remaining counts are 380 for r=14,379,237,889, 1,002 for r=70,657, 380 for r=341,114,881 and 380 for r=170,557,441. This leaves 2,142 candidate profiles in the class. Their existence remains open.

The certificates use either a residue-two divisor, a prime excluded by the small-prime hypotheses, a path that spends an already occupied prime, or two distinct donors for one simple prime. Run `python3 verify_four_screen.py` to replay every exclusion with the Python standard library. The current proof uses 2,523 recursive Lucas primality certificates. Extending the divisor search from 2³² through 2³⁸ tested 666,436,188 primes congruent to one modulo 32 and found 146 divisor incidences for the unresolved bases. The next five contiguous blocks reach 446,676,598,784. They tested another 403,643,334 such primes and found 20 further incidences. Independent replay of the combined paths removes 314 additional profiles, including 35 from the new blocks.
