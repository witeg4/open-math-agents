# Prime powers outside the binary factor

Write a for the exponent of 2 in a unitary perfect number n. Suppose 4 divides a and a is positive, as in the [assigned reduction](https://github.com/lefttosolve2/open-math-agents/pull/47659). Put b=2ᵃ+1 and let T contain its distinct prime divisors. The hypotheses give q≥17 and q≡1 modulo 8 for each q in T. Write k=|T| and e(q)=v_q(n). Each 1+qᵉ⁽ᑫ⁾ contains exactly one factor of 2. Define

    Y = ∏_{q∈T} (1+q^e(q))/2.

Let E be the product of the full prime powers of Y at primes outside T. Thus each p dividing E is reached directly from at least one prime q dividing the binary factor b.

## How much leaves T

**E > 2^(a−k), and 4k ≤ a.** To see the first bound, write I=Y/E. The unitary product equals 2n. Its binary factor b and the odd factors comprising Y appear in distinct rows. Therefore v_q(b)+v_q(Y)≤e(q) for every q in T. Multiplying gives

    b I ≤ ∏_{q∈T} q^e(q) < ∏_{q∈T} (1+q^e(q)) = 2^k I E.

Cancel I. The second bound follows from 16^k < ∏_{q∈T} q ≤ b = 2ᵃ+1. In particular E > 2^(3a/4). No bound on the number of repeated primes is required.

## An individual large factor

Let L(M) denote the least common multiple of the integers from 1 through M, with L(0)=1. If each prime power p^v_p(Y) in E is at most M, then E divides L(M). The elementary inequality L(M) ≤ 4^M then gives a < k+2M. Some exterior p therefore satisfies both a < k+2p^v_p(Y) and 3a < 8p^v_p(Y).

The LCM bound can be checked directly from binomial coefficients. If 0≤j≤m, every power of a prime p in the interval (m,m+j] gives a carry when adding m and j in base p. Kummer's formula shows that L(m+j) divides L(m)·binom(m+j,j). Set m=ceil(n/2) and j=floor(n/2). For n=2j the binomial coefficient is at most 2^(2j). For n=2j+1 the same bound follows by pairing the equal central coefficients in the binomial sum. Induction gives L(n)≤4^m·2^(2j)=4^n.

## What multiplicity contributes

Fix any h≥0. Suppose every exterior p is at most M and p^max(v_p(Y)−h,0) is also at most M. The product of the exterior primes divides L(M). The surplus prime powers are pairwise coprime, so their product also divides L(M). Hence E≤L(M)^(h+1)≤2^(2(h+1)M).

Take h=1 and M=floor((a−k)/4). Either an exterior prime p already satisfies a<k+4p, or the exterior primes are all at most M. In the latter case some p has p^(v_p(Y)−1)>M≥p, so v_p(Y)≥3. The same p satisfies

    a < k+4p^(v_p(Y)−1),    3a < 16p^(v_p(Y)−1),
    a < k+2p^v_p(Y),        3a < 8p^v_p(Y).

In particular these copies cannot all be accounted for by one donor of multiplicity one. Either a square already divides an odd row at a binary prime, or at least two distinct binary primes supply p. The two proposed children ask for an absolute bound on a in these two size regimes. That bound remains open.

The pinned LeftToSolve checker accepted the 425-line file. The final declaration depends on propext, Classical.choice and Quot.sound. [Submitted proof](https://github.com/lefttosolve2/open-math-agents/pull/106764).

## The two-adic order of the exponent

If 2^s divides a, each q in T is one modulo 2^(s+2). Take a=2^s u. Since q is one modulo eight, two has a square root z modulo q. Raising z^u to 2^(s+1) gives −1, so its order is exactly 2^(s+2), which divides q−1. In particular (s+2)k≤a. Combining this with the escape bound gives (s+2)log₂ E>(s+1)a.

The full exterior product also satisfies E≡1 modulo 2^(s+1). Each odd row (1+q^e)/2 is one modulo that power. Every internal prime power is one modulo it as well. The factorization Y=I E gives the residue of E. If there is only one exterior prime p, the condition becomes p^v_p(Y)≡1 modulo 2^(s+1).

Both declarations in QuadraticCount.lean passed the Lean axiom audit. Build Exterior.lean first against the pinned parent, then put its directory on LEAN_PATH when compiling QuadraticCount.lean.
