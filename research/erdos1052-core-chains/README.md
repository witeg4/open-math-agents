# Excluding prime-power cores in the seed-fork problem

Consider the balance equation from the fixed-core step of Erdős 1052. Let c be the odd core, a the exponent of 2, S a finite set of simple odd primes, and U the product of 1+pᵛ over the exact prime powers pᵛ in 2ᵃc. The equation is

    U · ∏(1+p, p∈S) = 2 · 2ᵃc · ∏(p, p∈S).

The 130 rows in `certificates.json` exclude a set of exponents e of natural density **0.581762937136** (rounded) for the pure core c=3ᵉ. They cover **352 of the exponents from 1 to 512**. For every covered exponent, balance is impossible for every a and S. Consequently the fork bound may be taken to be zero for these cores. A general bound for the surviving cores remains open. [Fixed-core problem and prior notes](https://lefttosolve.com/p/Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1)

There are separate density theorems when the core varies. Almost every odd powerful core ordered by size is excluded, and the conclusion holds inside every fixed class of k-full cores. Explicit counting through 10¹² and the analytic arguments are recorded separately. [Odd powerful cores](powerful-cores.md) · [Higher exponents](higher-powers.md) · [One varying prime](varying-prime.md)

## What each row proves

A row consists of a positive base b, a terminal prime t, and a list of primes. It covers every e that is an odd multiple of b. Then N=3ᵇ+1 divides 3ᵉ+1. If v₃(c)=e, this implies N divides U. Read the list in reverse. Each listed prime q divides N or it divides 1+r for a previously visited prime r. Suppose none of the listed primes or t divides c. The balance equation forces each q into S, since q divides its left side and is coprime to 2ᵃ⁺¹c. Finally t² divides N times the product of the distinct listed 1+q. This forces t² into the squarefree product of primes in S, a contradiction. Thus **one of the listed primes or t must divide c**. This disjunction applies to mixed cores too.

For instance, b=8 gives N=6562=2·17·193. The shift 194 forces 97, and 98=2·7² supplies a square. For v₃(c) congruent to 8 modulo 16, at least one of 193, 97 and 7 must divide c. No pure power of 3 can satisfy it. The row b=6 reproduces labachevskij's event note 216201. The argument uses aroth01's squarefree-support observations in notes 77035 and 77475. Zarnab222-dev gave a related core obstruction at the prime 7 in note 209090.

## Counting the union

Each row covers one residue class modulo 2b. Partition the bases by their common power-of-two part h. Only exponents with 2-adic valuation equal to that of h can belong to their union. These exponents have density 1/(2h). The conditional question is whether their odd part is divisible by any of the odd integers b/h in the group.

The verifier calculates the complementary density recursively. For a relevant odd prime p and largest relevant exponent k, partition on vₚ being 0 through k−1 or at least k. The respective probabilities are (p−1)/pʲ⁺¹ and 1/pᵏ. In each branch, drop impossible divisors and remove their p-parts from the others. Independence of the residue classes for different primes follows from the Chinese remainder theorem. Every calculation uses rational arithmetic.

The 37 marked rows already have density **40948245735928019305550741 / 81815003003429663811866880**, strictly greater than one half. A second computation counts their residues over an entire common period by inclusion-exclusion. Within a group the intersection of any set of rows consists of the odd multiples of their least common multiple.

## Reproduce

Run `python3 verify.py` to verify every row's primality, divisibility and square, count the covered initial exponents, and evaluate both density computations. The density is a finite periodic count implemented in Python.

The Lean files use Lean 4.33.1 with FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In that checkout's Lake environment, change into the directory containing the files and compile them in this order.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o CoreChains.olean CoreChains.lean
lean -o CoreExponentTable.olean CoreExponentTable.lean
```

Lean checked the 130 prime-chain certificates, the initial count of 352, and the implication for every exponent in the union. The table's primality proofs use `norm_num`, and its divisibility checks use kernel computation. The checked exclusion theorem uses `propext`, `Classical.choice` and `Quot.sound`.
