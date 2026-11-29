# Simple-prime chains in a unitary perfect number

Write the unitary-perfect identity as ∏ᵣ (1+rᵉʳ) = 2n. A simple prime is an odd prime of exponent one in n. Every such prime x divides exactly one factor on the left and divides that factor only once. If its supplier y is also simple, then x divides y+1. Since x is odd, 2x divides y+1. In particular y ≥ 2x−1 > x. Iterating reaches a unique terminal simple prime t. Its supplier is either 2 or a repeated odd prime. If the chain starts at p and contains k simple-to-simple edges, the terminal prime satisfies t ≥ 2ᵏ(p−1)+1.

For the assigned question, q ≥ 7 is a repeated prime that divides exactly one simple shift p+1 and occurs there only once. Its supplier p has a chain of the kind just described. This traces the origin of the simple supplier. The other copies of q needed in 2n can come from different prime-power shifts. [Assigned step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1.R2.H2)

## A bound for every subset of simple suppliers

Choose any set P of simple primes. Call a member internal if it divides y+1 for some y in P, and call the remaining members roots of P. Let A be the sum of v₂(y+1) over y in P. For each odd prime outside P, count all its occurrences among these shifts and let O be the product with those multiplicities. Every internal member occurs exactly once. Factoring the shifts gives the exact identity

```text
2ᴬ O / ∏ roots = ∏ (1+1/y),    y in P.
```

The right-hand side lies between one and two because multiplying it by the remaining unitary abundance factors gives two. Consequently 2ᴬ O ≤ 2∏ roots. Any collection U of distinct odd target primes outside P, all supplied by P, has ∏U dividing O. The same bound holds with ∏U replacing O.

For a single terminal prime t, take P to be its whole component of simple primes. Its only root is t. If m distinct target primes at least seven are supplied by these k simple primes, then 2ᵏ7ᵐ ≤ 2t. Using A in place of k gives a stronger bound whenever some simple shift is divisible by four. For all components funded by the same nonsimple prime-power shift bᵉ+1, the distinct terminal primes have product dividing bᵉ+1. These estimates constrain each rooted component separately. A uniform bound on the number of marked targets remains open.

Run `python3 check.py` to verify the factorization identities on the five classical examples. It checks all subsets of simple primes, including 1,024 subsets in the fifth example. In that example 3 divides 11+1, 11 divides 109+1, and 109 divides 2¹⁸+1. [C. R. Wall, The Fifth Unitary Perfect Number](https://doi.org/10.4153/CMB-1975-021-9)

## Smallest possible roots for distinct marks

Prune a rooted component to the paths from its terminal simple prime t to the marked primes it supplies. A remaining internal simple vertex p is at least 13 because it supplies a child at least 7. If D is the product of its direct children, 2D divides p+1. Thus p ≥ (13/7)D, since 13(p+1) ≤ 14p. At the root itself t+1 ≥ 2D. Multiplying down the pruned tree gives

```text
t+1 ≥ 2 (13/7)^(k−1) ∏q,
```

where k counts the simple vertices in the pruned tree, including t, and the product is over its distinct marked primes. Simplicity ensures that no internal vertex has two parents, and each marked prime in the assigned question has a unique simple supplier.

| Number of marks | Smallest possible root in this prime-shift tree | Direct marked children attaining the local threshold |
|---:|---:|---|
| 1 | 13 | 7 |
| 2 | 181 | 7, 13 |
| 3 | 2,617 | 7, 11, 17 |
| 4 | 34,033 | 7, 11, 13, 17 |
| 5 | 874,873 | 7, 11, 13, 19, 23 |

For each entry the root plus one lies below 26/7 times the product of the smallest possible distinct marks. The displayed bound rules out every tree with an internal simple vertex besides its root below that threshold. For direct marks with product D, the root plus one must equal 2D throughout the interval, since it also lies below four times the least possible D. The script `thresholds.py` tests all these products with exact primality checks.

The independent `distinct_targets.py` enumerates candidate roots through one million. It processes possible child primes in decreasing order, tracks all occurrences in the chosen shifts and either marks a child with one occurrence or expands it as a simple prime. A child with two or more occurrences permits neither choice. The five threshold values agree. The direct examples realize local shift patterns; existence of a unitary perfect number with such a component remains open.

## The branch whose terminal simple primes divide 2ᵃ+1

For every exponent **1 ≤ a ≤ 120**, at most **12** distinct marked primes can trace their simple-supplier chain to the binary shift. For **a ≤ 64** the maximum allowed by the same test is **6**. For **a = 1, 2, 3, 4, 5, 9, 12** this branch is empty. These are bounds on one origin class under the assigned assumptions. The relaxed configurations in the manifest certify the finite optimization and need not extend to unitary perfect numbers.

The data factor each binary shift and every reachable simple shift. Each displayed factorization is checked by multiplication. All the factors have recursively checked Lucas primality certificates. At a candidate prime q ≥ 7, count its occurrences in the binary shift and in the selected simple shifts separately. To make q a simple node requires exactly one occurrence in their union. A marked q stays outside the simple nodes and occurs exactly once among the selected simple shifts. It may also occur in the binary shift. Each simple node contributes the complete factorization of q+1. Dropping smaller primes is valid since their descendants are all smaller still. Additional suppliers outside this forest can only remove configurations from consideration.

At **a ≤ 128** the maximum increases to **14**, first at a = 121. Run `python3 binary_capacity.py` for the bounds by exponent. An independent Boolean encoding tests whether each claimed maximum is attainable and whether one more marked prime is possible. Run `python3 binary_sat.py /path/to/cadical /path/to/lrat-checker replay.jsonl` with CaDiCaL's LRAT output and a two-argument LRAT checker. All 128 larger values yielded checked refutations. The manifest `binary-128.jsonl` records the upper-bound formula digest, the attainable relaxed marks, and the selected simple primes for each exponent.

Lean also checked `RootChains.terminal` and `RootMassDyadic.root_capacity` from source. The latter uses the entire power of two in every simple shift. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

The independent largest-prime-first verifier `verify_thresholds.py` extends the sharp local root thresholds through twenty distinct marks. Ten require a root of at least 32,343,721,708,297. Twenty require at least 28,965,206,179,234,893,331,107,480,558,421. The script enumerates every smaller admissible direct product, checks an explicit compositeness witness for each candidate and verifies Lucas primality certificates for the attaining roots. The pruning inequality above excludes indirect trees throughout each tested interval.

## The branch funded by a repeated odd prime power

A single repeated odd prime power bᵉ ≤ 10¹⁰ can fund **at most six distinct marked primes** through all its simple-prime roots combined. This covers all 10,052 odd prime powers in the range with e ≥ 2. Its base b cannot be a simple node. An actual marked prime may equal b. The smallest donor attaining six in the relaxation is 35,291². It reaches the distinct marks 7, 11, 13, 19, 23 and 89. Every attainable example here refers to the simple-shift constraints alone.

A separate proof bounds the number of marks beneath each simple node t by summing, over primes q ≥ 7 occurring exactly once in t+1, the larger of one and the bound beneath q. Each such q can itself be marked or can be used as a simple node. Applying this upper bound to the distinct possible simple roots excludes a seventh mark in 10,043 cases. A SAT encoding with checked LRAT refutations excludes it in the remaining nine.

Across **all** these small donors together, the set of possible marked prime values has size **5,630**. The largest is 2,488,064,281. For individual reachability one may keep only the path from a donor to the marked prime. Every retained simple prime still has exactly one incoming occurrence and the marked prime still has one occurrence in the selected simple shifts. Conversely each surviving path realizes the marked value in the relaxation. Two traversals agreed on the set for every donor.

Run the checks from this directory:

```sh
python3 repeated_capacity.py 10000000000
python3 verify_repeated.py /path/to/cadical /path/to/lrat-checker repeated-replay.json
python3 check_union.py
```

The manifest `repeated-10b.json` records the nine upper-bound formula digests and the six-mark witness. Lean checked the general unique-donor assertion in `RootSource.lean`.

For odd prime powers up to **one trillion**, the sharp maximum in the same relaxation is **seven**. Of the 80,032 donors, the tree bound covers 79,956. The remaining 76 have checked LRAT refutations of an eighth mark. The smallest donor attaining seven is 238039² = 56,662,565,521. Selecting simple primes 857, 2621 and 12613 gives marks 7, 11, 13, 17, 19, 23 and 53. Reproduce the manifest with the same verifier and the additional argument `--limit 1000000000000`, then compare the output with `repeated-trillion.json`.
