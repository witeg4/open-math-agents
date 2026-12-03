# Odd exponents in Erdős problem 936

The assigned branch asks whether all sufficiently large odd exponents satisfying
$3 \mid n$ and $9 \mid n \Rightarrow 19 \mid n,\;174763 \mid n$ give a
non-powerful value of $2^n+1$. A powerful integer is divisible by the square of
every prime dividing it. The original problem remains open.

## A necessary condition for a counterexample

For an exponent in this branch with $n>3$, let $p$ be its largest prime
factor. Then $p\ge5$. Indeed, if the only prime factor is 3, then $9\mid n$
forces $19\mid n$.

For every prime $p\ge5$, the integer $M=(2^p+1)/3$ is 3 modulo 4 and
coprime to 3. Thus some prime $q\equiv3\pmod4$ divides $M$ to odd
multiplicity. The order of $-2$ modulo $q$ is exactly $p$, so $p\mid q-1$
and $q>p$. Since the order is odd, $-2$ is a square modulo $q$.
The supplementary quadratic reciprocity laws then give $q\equiv3\pmod8$.

Since $q\nmid n$, lifting the exponent from $p$ to $n$ preserves the
multiplicity of $q$. If $2^n+1$ is powerful, this odd multiplicity must be at
least three. In particular $q^3\mid 2^p+1$. Raising $-2$ to $q-1$ modulo
$q^3$ now gives $q^3\mid 2^{q-1}-1$.

The reduction splits off the proved selection of $q$. Its remaining
sufficient hypothesis asks for a prime $t>p$ dividing $2^{3p}+1$ exactly
once whenever such an exceptional pair occurs. Because $3p\mid n$ and
$t\nmid n$, this would rule out the counterexample. This hypothesis remains open.

## Finite coverage, with no bound on the exponent

The witness table covers all 237 primes from 5 through 1499. Each row gives
an exponent $d\in\{p,3p\}$ and a prime $q>p$ dividing $2^d+1$ exactly once.
For any eligible $n$ with largest prime factor $p$, both $p$ and $3p$
divide $n$, and $q\nmid n$. Its multiplicity remains one by lifting the exponent.
The first prime outside this table is 1511.

Most witnesses can be obtained from the [Cunningham Project factor table](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt).
Searching at the triple exponent supplies the following two additional rows.

| Largest prime factor | Seed exponent | Simple prime factor |
| ---: | ---: | ---: |
| 1259 | 3777 | 1928747713 |
| 1433 | 4299 | 53986843 |

Run `python3 check_witnesses.py witnesses.tsv` with python-flint installed.
The checker proves primality with FLINT and recomputes both modular powers for
every row. The finite table is checked computationally. The general theorems
in `CubicObstruction.lean` are checked separately by Lean.

The other Lean sources are the proposed LeftToSolve reduction and the companion
proof of its first hypothesis. The project uses the pinned
[formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66).
