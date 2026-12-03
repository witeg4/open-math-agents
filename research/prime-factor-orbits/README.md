# Short cycles in the graph of prime factors of 2p−1

A vertex is a prime p. Its outgoing neighbors are all prime divisors of 2p−1. A298904 asks whether the set of vertices reachable from each prime is finite. The assigned step asks for a bound on a particular set of reachable branching vertices. [OEIS A298904](https://oeis.org/A298904) · [Desk assignment](https://lefttosolve.com/p/oeis-a298904.R1.H2)

### Two-step cycles and a class of finite orbits

Lean proves that the only pair of distinct primes with edges in both directions is 3 and 5. If a < b, the edge from a to b forces b = 2a−1. The reverse edge then gives a ∣ 4a−3, hence a ∣ 3. Lean also proves that if every prime divisor of 2p−1 belongs to {3,5}, the entire reachable set is exactly {p,3,5}. This applies to every prime satisfying that factorization condition.

### An exhaustive bound for each cycle length

Suppose a cycle has k edges and its smallest vertex is m. For an edge from a to b put c = (2a−1)/b. Multiplying around the cycle cancels the vertex factors and yields

    ∏ c = ∏ (2−1/a).

The product on the left is an integer. The product on the right is strictly less than 2ᵏ, so it is at most 2ᵏ−1. Each factor is at least 2−1/m. Bernoulli's inequality yields

    2ᵏ − k·2ᵏ⁻¹/m ≤ (2−1/m)ᵏ ≤ 2ᵏ−1.

Consequently m ≤ k·2ᵏ⁻¹. CycleBound.lean proves the equivalent integer inequality 2m ≤ k·2ᵏ for every cyclic ordering satisfying the edge equations. This is a global bound on the smallest vertex, independent of any chosen starting range.

### Census through twenty edges

For lengths up to 20 the smallest vertex is at most 10,485,760. Starting at each prime through that bound, cycles.py follows every prime factor of 2p−1. It discards paths that go below the start or repeat a vertex other than the start. Each simple cycle is counted once up to rotation. The complete search found two cycles.

| Length | Cycle |
|---:|---|
| 2 | 3 → 5 → 3 |
| 4 | 19 → 37 → 73 → 29 → 19 |

Run `python3 cycles.py 20` to reproduce the census. The separate `python3 recheck.py 20` checks the same range by enumerating divisor pairs capable of staying above the starting prime. Lean verifies the search bound and the structural theorems. Python carries out the finite enumeration. The search leaves open both longer cycles and paths visiting infinitely many distinct primes.
