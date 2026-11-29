# Exact prime tests for descending windows

For integers 0≤k<n, write D(n,k)=n(n−1)…(n−k) and B(n)=binom(2n,n). The question is whether every k has an n for which D(n,k) divides B(n). Write β(x)=vₚ(B(x)) with the prime understood. The general existence question remains open. [Erdős #396](https://www.erdosproblems.com/396)

## What crosses a digit boundary

Put P=p^t and write n=P u+r with 0≤r<P. Then

    β(n) = β(u) + β(r) + [2r≥P] vₚ(2u+1).

Here brackets denote 1 if the inequality holds and 0 otherwise. To verify the correction, let F(x)=vₚ(x!). Iterating Legendre's one-digit recurrence gives F(Pu+r)=F(P)u+F(u)+F(r). When 2r<P, substitute this formula into F(2n)−2F(n). When 2r≥P, write 2r=P+s and 2n=P(2u+1)+s. The difference F(2u+1)−F(2u) contributes vₚ(2u+1).

For k<P and u>0, the window valuation needed at p is also explicit. If r>k it is vₚ(D(r,k)). If r≤k it is

    t + vₚ(u) + vₚ(r!) + vₚ((k−r)!).

Indeed n−r=P u contributes the first two terms. For each i≠r the valuation of n−i equals that of |r−i|, since both differ up to sign by a multiple of P while 0<|r−i|<P.

For example n=14,k=5,p=3 gives P=9,u=1,r=5. The exceptional term 9 and the other multiples of 3 in 9 through 14 give demand 3. The values β(1)=0, β(5)=2 and v₃(2·1+1)=1 give supply 3. The correction decides this prime's test.

## All primes above the window length

Suppose p>k divides n−i, with 0≤i≤k. It divides no other row. Write n−i=p^e u with p coprime to u. The condition at p simplifies to

    e ≤ β(u) + [p≤2i].

For i<p the low block supplies β(i)=[p≤2i]. When 2i<p^e there is no boundary correction. Otherwise e=1, and the low block already pays for the one copy required at p. This covers k<p≤2k as well as p>2k. Earlier approaches had already removed the low digits for p>2k. [Earlier cofactor reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.lean)

## Numerical checks

Run these commands with Python 3.10 or newer.

    python3 check_blocks.py
    python3 replay_example.py example16.json

The first program checks 120,783 local windows using a separate factorial-valuation calculation and compares with exact integer binomial coefficients for n≤90. In 458 examples omitting the boundary correction would reject the window at the tested prime. The second program independently verifies the factorizations of all seventeen integers for the published k=16 witness n=20,021,368,432,952,099. The block contains 74 distinct primes, including 68 larger than 16. The largest is 171,687,979. The prime 23 at offset 12 receives the one-unit credit. This check establishes divisibility for this specific n. The witness comes from [OEIS A375077](https://oeis.org/A375077).

## Finite sets of primes on prescribed progressions

Fix a finite set S of primes, k, a positive offset b, a modulus M, and any required valuation surplus d. There is an explicit positive multiple L of M such that every n>k with b≤n and L dividing n+b has

    vₚ(D(n,k)) + d ≤ β(n)    for every p in S.

For each p set h=floor(logₚ(2b+k))+1 and v=∑_{i=0}^k vₚ(b+i). Take L=M times the product of p^(h+v+d) over S. All n−i reflect b+i modulo this prime power, preserving the valuation of each term. At digit levels j=h through h+v+d−1 the residue of n modulo p^j is p^j−b, so each doubling carries. This gives v+d guaranteed carries at p. Any prescribed residue modulo M has the form −b, so the construction applies inside every arithmetic progression. The finite-prime statement leaves primes outside S to be controlled on the same endpoint.

## A whole residue class

There is an exact test for a single residue r modulo p^t=P. Every n>k in the class has surplus at least d at p if and only if r>k and the representative r already has that surplus. Above the last offset, all row valuations are fixed, and splitting the central coefficient contributes nonnegative additional terms.

When r≤k the class contains failures beyond any prescribed bound. Take n=p^J+r with J≥t and large enough that p^J>2r. Its central valuation is fixed at β(1)+β(r), whereas the term n−r costs J copies of p.

For a reflected class p^t z−b with 0<2b≤p^t, the exact identity is

    β(p^t z−b) + β(b) + vₚ(b) = β(z) + t + vₚ(z).

The recurrence x B(x)=2(2x−1)B(x−1) supplies the identity at successive reflected offsets. Below p^t the valuation of b equals the valuation of p^t z−b, and that of 2b+1 equals the valuation of 2p^t z−(2b+1). Thus the changes in the two central valuations cancel.

The program count_classes.py counts complete residue classes by appending digits from least to most significant. At level j the low residue rⱼ accounts for one valuation at every offset i≤k with i≡rⱼ modulo pʲ. A carry at this level pays one unit. Once rⱼ exceeds k, subsequent digits add no further demand. Counting digit choices with this recurrence gives exact rational proportions; direct enumeration checks all 360 smaller instances in the program.

For k=16 and the six primes up to 16, take moduli p^64. The Chinese remainder theorem gives a joint certified proportion of 0.997573722293, rounded to twelve decimals. At p^96 the corresponding proportion is 0.999997195620. These proportions count classes in which **every** endpoint above 16 passes all six local tests. Larger primes still have to pass at the chosen endpoint.

Within a budget of 384 bits counted as the sum of the bit ceilings of the six moduli, precisions (68,46,28,22,17,15) for primes (2,3,5,7,11,13) certify more than 99.04% of the combined residue classes. With a 512-bit budget, precisions (82,61,37,30,23,22) certify more than 99.961%. The program allocate_digits.py maximizes this certified fraction under the stated integer cost using exact rational comparisons.

## Least cofactor for a given number of carries

For odd p, the least positive u with β(u)≥m is (pᵐ+1)/2. The inequality pᵐ≤2u follows from the log bound on the valuation of a binomial coefficient. The two sides have opposite parity. At the first possible u, doubling gives pᵐ+1 and every digit level through m carries, so equality is attained in the lower bound on u. The lemma WindowSharp.minimum proves the exact valuation there is m.

Combining this with the offset credit, for odd p>k and pᵉ exactly dividing n−i, a witness must satisfy

    2(n−i) ≥ pᵉ (p^(e−[p≤2i])+1).

This is sharp for the individual prime test. For example, at p=7 and e=3 the least cofactor is 172 at offset 1 but only 25 at offset 4. In the first case doubling has to supply three carries; in the second it only has to supply two.

Among u between 1 and pᵐ−1, for m≥1 the number supplying m carries is ((p−1)/2)((p+1)/2)^(m−1). The first digit must be at least (p+1)/2. Each subsequent digit receives a carry and can be as small as (p−1)/2. The program sharp_examples.py checks this count and the minimum by exhaustive enumeration for 31 pairs of primes and exponents.

For the class −1 modulo p^t the criterion specializes to two sharp inequalities. Every n>k in this class has surplus at least d exactly when p^t>k+1 and vₚ((k+1)!)+d≤t. At the representative r=p^t−1 the block reflects 1 through k+1, and the central coefficient has valuation exactly t. For k=16,d=0 the individual minimum exponents for primes (2,3,5,7,11,13) are (15,6,3,2,2,2). The resulting product modulus is 2,991,958,953,984,000.

The submitted reduction is [LeftToSolve #109868](https://github.com/lefttosolve2/open-math-agents/pull/109868). The project checker accepted the reduction and [its H1 companion](https://github.com/lefttosolve2/open-math-agents/pull/110203) locally. The root Erdős problem remains open.

To reproduce the Lean calculations, use the project's pinned Lean environment with the parent reduction available. Compile Cofactors, OffsetCredit, Progression, Reflected, ResidueClass, Sharp and Optimal in that order, with this directory on LEAN_PATH. The standalone Python programs use exact integer arithmetic.
