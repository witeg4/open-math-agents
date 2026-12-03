# Two Jacobi signs between n and 2n

For each integer n > 6, the desk asks for a prime p between n and 2n with (-n/p) = -1. It also asks for a prime with (2n/p) = 1 when n > 5 and 2n is nonsquare. The two primes may differ. The results here concern [mo-332147.R1.H2](https://lefttosolve.com/p/mo-332147.R1.H2).

## 1,016 square classes

Write n = u s² or n = 2u s², where u is odd and squarefree and s is positive. Both assertions of the assignment hold whenever u ≤ 1,249. This includes all squares, all twice-squares and 1,014 further classes. For n ≥ 1,000,000 the same prime supplies both signs in all of these classes.

If p is prime, n < p < 2n, and p ≡ −1 modulo 8u, then (2/p) = 1, (−1/p) = −1, and (s²/p) = 1. Quadratic reciprocity gives (u/p) = 1. Indeed (p/u) = (−1/u), and the reciprocity sign is (−1/u) since p ≡ 3 modulo 4. Thus (−n/p) = −1 and (2n/p) = 1. The proof file verifies the sign calculation for arbitrary odd u, including u = 1.

For n ≥ 8,000,000,000, take q = 8u and the reduced residue class −1 modulo q. Theorem 1.2 of Bennett, Martin, O’Bryant and Rechnitzer bounds the error in θ(x;q,−1) by x/(840 log x) for q ≤ 10,000 and x ≥ 8,000,000,000. Subtracting the estimates at 2n and n gives a lower bound strictly greater than n(1/φ(q) − 3/(840 log n)). This is positive because φ(q) ≤ q/2 ≤ 5,000 and log n > 22. Hence a prime occurs in (n,2n]. The upper endpoint is composite. [Published theorem, equations (1.10)–(1.12)](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf)

From 1,000,000 to the analytic cutoff, the verifier uses overlapping integer intervals. A prime p ≡ −1 modulo 8u with a < p < 2a works for every integer from a through p−1. The next interval starts at p. All 6,848 covering primes were checked by trial division with a sieve extending beyond their square roots. Below 1,000,000 the verifier directly checks each applicable sign by Euler's criterion. It checks all 48,452 distinct inputs in the square classes from n = 6 onwards. Run `python3 verify.py` to reproduce both finite checks. The analytic estimate and finite computations are external to Lean.

An independent witness criterion holds whenever 2n−p is a positive square and the prime p is 5 or 7 modulo 8 in the required interval. Then (2n/p) = 1 and (−2/p) = −1, giving (−n/p) = −1 by multiplicativity.

## How many exceptions could remain?

For every ε > 0, at most Oε(X^(1/2+ε)) integers n ≤ X can fail to have a *single* prime supplying both signs. Among squarefree n the bound is Oε(X^ε). These are asymptotic deductions from the quadratic large sieve. They leave the existence of individual exceptions open.

Take Y ≤ n ≤ 3Y/2. Let P consist of primes congruent to 7 modulo 8 strictly between 3Y/2 and 2Y. Every such prime is in (n,2n), and M = |P| is asymptotic to Y/(8 log Y) by the prime number theorem for this fixed progression. For p in P, a single prime works when (u/p) = 1. Quadratic reciprocity gives (u/p) = (−1/u)(p/u). Thus, if no common witness exists, the M summands (p/u) for p in P all have the same sign. No summand vanishes because u ≤ n < p.

Use the indicator of P for the coefficients in Heath-Brown's Theorem 1, with the two lengths bounded by 2Y. The sum over odd squarefree u ≤ 3Y/2 of the squares of the character sums is Oδ(Y^(1+2δ) M). A kernel failing the common-witness condition contributes M², so there are Oδ(Y^(2δ) log Y) possible exceptional kernels in the block. Each kernel occurs for at most 2√(3Y/2) values n. Among squarefree inputs only u and 2u can occur. Summing over blocks with successive endpoints in ratio 3/2 and choosing δ sufficiently small proves both estimates. The same argument bounds the inputs having fewer than M/4 common witnesses, since their character sum has magnitude at least M/2. [Heath-Brown, Theorem 1, p. 237](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf)

The Lean file handles the two local witness criteria. The density argument above is a paper proof.
