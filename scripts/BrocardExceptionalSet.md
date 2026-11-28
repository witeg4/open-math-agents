# Exceptional prime-square intervals in Brocard's conjecture

Let $p^+$ be the prime immediately after $p$. For $Y\ge3$, let $E(Y)$ be the set of primes $p\in[Y,2Y]$ for which $(p^2,(p^+)^2)$ contains fewer than four primes. For every $\varepsilon>0$,
$$\#E(Y)\ll_\varepsilon Y^{0.14+\varepsilon}.$$

## Charging an exception to a prime gap

The next prime after an odd prime $p$ is at least $p+2$. Split $[p^2,(p+2)^2]$ at $p(p+1)$, $(p+1)^2$ and $(p+1)(p+2)$. If all four open subintervals contain a prime, the four primes are distinct. For each exception choose an empty subinterval $(a,b)$. Inspection of the four endpoints gives
$$b-a\ge p,\qquad (b-a)^2\ge a.$$

Let $u$ be the largest prime at most $a$. Its successor $u^+$ is at least $b$. The integer positions in $(a,b]$ lie in $(u,u^+]$, and $(u^+-u)^2\ge u$. Distinct exceptional primes have disjoint chosen intervals, even when their intervals lie within the same prime gap. Counting the positions gives the finite bound
$$Y\,\#E(Y)\le
\sum_{\substack{u\le(2Y+2)^2,\ u\text{ prime}\\(u^+-u)^2\ge u}}(u^+-u).$$

## Applying the analytic estimate

Järviniemi's large-gap theorem bounds the total length of gaps starting at primes $u\in[x,2x]$ with $u^+-u\ge\sqrt x$ by $O_\delta(x^{0.57+\delta})$ for each $\delta>0$. In each dyadic block a gap in the displayed sum meets that threshold. Geometric summation bounds the entire sum through $X$ by $O_\delta(X^{0.57+\delta})$. Take $X=(2Y+2)^2$, divide by $Y$, and set $\delta=\varepsilon/2$. [O. Järviniemi, *On large differences between consecutive primes*](https://arxiv.org/abs/2212.10965).

Summing once more over dyadic ranges gives the same exponent for all exceptional starting primes up to $Y$. Thus their proportion among primes tends to zero by the classical prime-counting lower bound. Eventual absence of exceptional intervals remains open in this argument.

The accompanying Lean file checks the finite charging inequality and converts a dyadic input bound into the exceptional-set exponent. The analytic prime-gap estimate enters as a stated hypothesis.
