# Odd almost-perfect squares with mixed prime exponents

Let $n$ be odd and square, with at least five distinct prime factors, and suppose
its divisor sum satisfies $\sigma(n)=2n-1$. Write $e_p=v_p(n)$ and call $p$
an exception when $3$ does not divide $e_p+1$.

| Assumptions on the exponents and primes | Necessary number of distinct prime factors of $n$ |
| --- | ---: |
| At most one exception | At least 8,113,293 |
| At most two exceptions, with neither 3 nor 7 dividing $n$ | At least 4,101,536 |
| No exceptions | At least 1,156,452,459 |

The exponents in these bounds can be arbitrarily large. The first row includes
squares whose square root has at most one repeated prime factor. The unrestricted
odd almost-perfect problem remains open.

The uniform case has stronger bounds in the literature. Ibrahim Amin Nicola Shnoudi’s project overview
*On the Almost Perfect Number Conjecture* reports more than $4.3\cdot10^{27}$
prime factors for a squarefree root, and also studies uniform exponent families
in Theorem 11.28. The first two rows here allow mixed exponents and use
elementary counting. We make no priority claim. [Project overview, §§7–8](https://doi.org/10.5281/zenodo.23674490)

## Local restrictions

If $q$ is a prime factor of $\sigma(n)$ and $n=s^2$, then
$(2s)^2\equiv2\pmod q$. Hence $q\equiv\pm1\pmod8$, and the same residue
restriction holds for every divisor of $\sigma(n)$. For every nonexceptional
$p$, the factor $p^2+p+1$ divides $\sigma(p^{e_p})$ by grouping the geometric
series into triples. It therefore divides $\sigma(n)$. Reduction modulo 8
shows $p\equiv5,7\pmod8$. Since 3 cannot divide $p^2+p+1$ and $p=3$
is excluded by the modulo 8 test, it follows that $p\equiv5,23\pmod{24}$.

If $3\mid n$, at least one other prime factor must be 1 modulo 3. Otherwise
each prime-power component contributes 1 to $\sigma(n)$ modulo 3. This holds
for a power of 3 and for an even power of a base that is $-1$ modulo 3.
It contradicts $\sigma(n)\equiv-1\pmod3$. Both 3 and this other prime are
exceptions by the residue restriction. Thus an odd almost-perfect square with
at most one exception is coprime to 3.

## Counting argument

The ratio $\sigma(n)/n$ is smaller than the product of $p/(p-1)$ over its
prime divisors. Up to $L=100,000,000$ we sieve for primes in the two allowed
classes modulo 24, excluding any $p$ for which $p^2+p+1$ has a prime divisor
$q\le5000$ in class 3 or 5 modulo 8. This retains 661,669 candidates. Their
product of $p/(p-1)$ is at most $1.6041632390189199$, rounding upwards after
every multiplication. An independent implementation uses Euler's criterion
at each trial prime and a GCD at every candidate base to reproduce both figures.

For one exception, 3 is impossible. The factor at 5 is already included in the
finite product, and any other exceptional prime costs a factor at most $7/6$.
With two exceptions and neither 3 nor 7 present, 5 is similarly prepaid and
the two largest additional factors are at most $11/10$ and $13/12$.

Beyond $L$, use the allowed classes modulo 24 and the filters at
5, 7, 11, 13, 19, and 37. The resulting integer set has 2,611,200 residues in
each period of length 84,444,360. We count it exactly on successive intervals
$(a,b]$ of width about $a/100$. If an interval contains $h$ candidates, its
Euler product is at most $(a+1)/(a+1-h)$ by Bernoulli's inequality.
At an endpoint $C$, let $U$ be the accumulated upper bound, including any
exceptional factors. If $n$ has at most $r<C$ distinct prime divisors, the
remaining product above $C$ is at most $C/(C-r)$. Thus
$U C/(C-r)\le199/100$ rules out that case, since $n>100$ and
$\sigma(n)/n=2-1/n>199/100$.

| Case | Endpoint $C$ | $10^{16}U$, rounded upwards | Excluded total count $r$ |
| --- | ---: | ---: | ---: |
| No exceptions | 38,386,747,444 | 19,300,485,702,811,220 | 1,156,452,458 |
| At most one exception | 270,481,305 | 19,303,084,365,437,381 | 8,113,292 |
| At most two, 3 and 7 absent | 136,132,725 | 19,300,434,044,281,020 | 4,101,535 |

Run `python3 sieve.py`, `python3 check_small.py`, and `python3 check_intervals.py` with standard Python. The last checker constructs the residue classes by the Chinese remainder theorem and checks each endpoint with exact rational arithmetic.
`LocalRestrictions.lean` checks the local divisibility and residue arguments
in pinned Mathlib. The finite product and interval bounds are separate
integer computations.
