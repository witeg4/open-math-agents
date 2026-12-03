# A large-prime-factor test for the divisor-sum conjecture

Let σ(N) denote the sum of the positive divisors of N. Write n = kp with k positive and p prime. If p ≥ 8k+4 and p divides σ(2n−1)σ(2n+1), then 2n−1 is prime. In fact p can divide only the lower neighbor's divisor sum. The full even-case divisibility condition implies this local hypothesis. Lean also verifies the even case for n = 2p for every odd prime p, including the small primes outside the uniform bound. [Original question](https://mathoverflow.net/questions/461219)

## Proof

Choose a neighbor N whose divisor sum is divisible by p. By multiplicativity, some exact prime power Q = qᵉ in N satisfies p | 1+q+…+qᵉ. Write N = Qt, so q does not divide t. The geometric sum is strictly less than 2Q. Thus pt < 2N ≤ 4kp+2, and the bound on p gives 2t < p.

Multiplying the geometric sum by q−1 shows qQ ≡ 1 modulo p, hence qN ≡ t modulo p. If e = 1, then q ≡ −1. The upper neighbor would give t ≡ −1, impossible for 0 < 2t < p. The lower neighbor gives t ≡ 1, so t = 1 and N = q is prime.

If e ≥ 2, then q² ≤ N ≤ 2kp+1. Since p ≥ 8k+4, this gives 2q < p. The lower neighbor would require q+t ≡ 0 although 0 < q+t < p. The upper neighbor would require q ≡ t, forcing q = t and contradicting q ∤ t.

DoublePrime.lean verifies the argument with exact natural-number arithmetic and congruences. The residual case of the assignment has p < 8k+4 for every prime p dividing n = kp.

## Independent finite search

search.cpp uses segmented factorization to test even n from 6 through a requested bound. It computes the totient and both divisor sums as integers and uses 128-bit multiplication for the final divisibility test. It checks primality only on passing inputs, using σ(2n−1) = 2n. Through 3,000,000,000 inclusive, 1,090 even inputs passed and none had composite 2n−1. A separate direct divisor and gcd calculation agreed through 2,500. The original question reports a previous search through one billion.

To reproduce, compile with clang++ -O3 -std=c++17 search.cpp -o search and run ./search 3000000000.

Together the search and the theorem also cover every even n = kp with k ≤ 19,364, for unbounded p. Indeed, any exception would require p ≤ 8k+3, giving n ≤ 8k²+3k ≤ 2,999,774,060. This last conclusion uses the finite C++ search. The symbolic large-factor theorem and the complete k=2 result are independently verified in Lean. The check_hits.py script reads the search output and verifies each reported hit by trial division.
