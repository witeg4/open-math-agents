# Many even integers have Sun prime-offset witnesses

The desk step for OEIS A234809 asks about every even n > 4000. Its nontrivial alternative requires odd primes r < s with rs < n such that both n−(r+s−1) and 2(r+s−1)+1 are prime.

**Partial theorem.** There are absolute constants c₁,c₂ > 0 such that, for every sufficiently large X, at least c₁X even integers n in [X,2X] have composite n−1 and admit at least c₂√X/(log X)² distinct offsets d = r+s−1 satisfying that alternative. The offsets can all be taken between D and 2D for D = ⌊√X/2⌋. This gives a positive lower density and many witnesses on that set. Coverage of every even integer remains open.

## A supply of admissible offsets

Take the integers D ≤ d ≤ 2D with 2d+1 prime and d ≡ 3 mod 4. The prime number theorem in the progression 7 mod 8 supplies ≍ D/log D of them. Discard the ones for which d+1 has no representation as a sum of two primes. Montgomery and Vaughan’s exceptional-set theorem discards O(D^(1−δ)) values for an absolute δ > 0. Call the remaining set A and write K = |A|. Thus K ≍ D/log D. [Montgomery and Vaughan, *The exceptional set of Goldbach’s problem*](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf)

For d in A, the even integer d+1 is divisible by 4 and exceeds 4. Any representation d+1 = r+s uses odd primes, and equality of the summands would make their common value an even integer greater than 2. Order the two as r < s. Then rs ≤ (d+1)²/4 < X for sufficiently large X. One such pair per offset suffices.

## First and second moments

For X ≤ n ≤ 2X let R(n) count d in A for which n−d is prime. All the primes involved here are odd and all these offsets are odd, so R vanishes on odd inputs. Uniformly for d in A, the interval [X−d,2X−d] contains ≍ X/log X primes, by the prime number theorem (it contains a fixed interior interval of proportional length). Therefore

    Σₙ R(n) ≍ X K/log X.

The diagonal terms of Σₙ R(n)² are exactly Σₙ R(n). For distinct d,e in A, apply the prime-pair upper-bound sieve with h = |d−e| to the two translates n−d,n−e. Their joint count is

    ≪ X S(h)/(log X)²,     S(h) = ∏_{ℓ|h, ℓ odd prime} (ℓ−1)/(ℓ−2).

The constant is uniform in these shifts. For example, take F(m)=m(m+h) in Theorem 1.1 of Green and Tao, with N=2X rounded up and exponent 4. On an arc of length ≍1/N around zero all terms of the exponential sum have real part bounded below by a positive constant. Its L⁴ bound gives a count ≪ singular-series(F) N/(log N)². For even h the singular series is a fixed absolute constant times S(h), by the one-root and two-root local factors. The coefficients satisfy the required bound and h ≠ 0. [Green and Tao, *Restriction theory of the Selberg sieve, with applications*](https://arxiv.org/pdf/math/0405581)

### Averaging the singular factor over the thin offset set

Put w(1)=1 and w(q)=∏_{ℓ|q}1/(ℓ−2) on odd squarefree q, zero elsewhere. Then S(h)=Σ_{q|h}w(q). Fix d in A. For q ≤ √D with w(q)>0, e ≡ d mod q forces the prime 2e+1 into the class 2d+1 mod q. This class is reduced because 2d+1 is a prime larger than q. Brun–Titchmarsh therefore bounds the number of such offsets by O(D/(φ(q)log D)), uniformly. The sum of w(q)/φ(q) converges since its Euler factors are 1+1/((ℓ−2)(ℓ−1)). The total contribution from small q for this fixed d is O(D/log D). [Montgomery and Vaughan, *The large sieve*](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

For √D < q ≤ D the progression has at most D/q+1 elements, even before imposing primality. For each fixed ε > 0, w(q) ≪ε q^(−1+ε), since ℓ/(ℓ−2) ≤ ℓ^ε for all sufficiently large primes. Thus the large-q contribution is Oε(D^(1/2+ε)+D^ε), also O(D/log D) on choosing ε=1/8. Distinctness ensures q ≤ |d−e| ≤ D. Summing over d gives

    Σ_{d ≠ e in A} S(|d−e|) ≪ K D/log D ≪ K².

It follows that Σₙ R(n)² ≪ XK²/(log X)², since K exceeds log X for large X.

## Extracting the inputs

Write μ=K/log X. The first moment is at least aXμ for some a>0, and the second moment is at most bXμ². For large X, inputs with R(n)<aμ/4 contribute at most (X+2)aμ/4 ≤ aXμ/2. Cauchy–Schwarz on the remaining inputs gives at least a²X/(4b) of them. Removing those with prime n−1 discards only O(X/log X). For every remaining n the counted offsets supply the required witnesses, and μ ≍ √X/(log X)².

[Moments.lean](Moments.lean) contains the elementary witness transfer and finite second-moment inequality. The prime-distribution and sieve estimates above are used as published mathematical theorems.
