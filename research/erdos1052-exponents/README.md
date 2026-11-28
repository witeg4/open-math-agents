# Exponent restrictions for unitary perfect numbers

Let n be unitary perfect, and write aₚ=vₚ(n). For every odd prime q, let S(q) consist of the prime divisors p of n for which q divides 1+p^aₚ. The following bound weights each incoming component by the exponent of q in aₚ.

```
Σ_{p∈S(q)} (1+v_q(aₚ)) ≤ v_q(n).
```

Indeed, write a=qˢu with s=v_q(a). In the field modulo q, repeatedly raising to the q-th power fixes every element. Thus q divides xᵘ+1 whenever it divides xᵃ+1. The odd-prime lifting-the-exponent lemma gives v_q(xᵃ+1)=v_q(xᵘ+1)+s≥1+s. Sum over prime-power components in the unitary balance ∏ₚ(1+p^aₚ)=2n. The imported balance formula is from adammcarter's first merged reduction for Erdős 1052.

Suppose z is the unique odd prime with z² dividing n. An odd prime dividing both aₚ and its successor 1+p^aₚ must then equal z. For p=z, this cannot happen, because z does not divide 1+z^a_z. The exact conclusion is

```
gcd(a_z,1+z^a_z) = gcd(a_z,2).
```

A common factor 4 would make a_z even and a square congruent to −1 modulo 4. For the distinguished exponent m=v₂(n), every odd prime common to m and 2^m+1 must likewise equal z. If q is any odd prime divisor of 2ᵇ+1 different from z, no odd multiple of bq can be m. For example 2731 divides 2¹³+1, so for z<2100 every odd multiple of 35503 is excluded.

## An exceptional case removed

For 7≤z<2100 the congruence m≡2048 (mod 4096) is impossible, including the previously permitted z=743 case of the assigned H4. The known prime 974849 divides 2²⁰⁴⁸+1, so it must divide 2^m+1 and hence n in that congruence class. It is larger than z and therefore occurs once. Its successor 974850 is divisible by 25, forcing 5² to divide n, in contradiction with the uniqueness of z. The same Fermat factor and successor chain had already appeared for exceptional prime 3 in adammcarter's sibling reduction, theorem `k18_d2048`. This proof transfers the chain to the entire H4 range. The general uniform bound for m remains open.

## When 3 has exponent eleven

Suppose 3 is the only odd prime whose square divides n, v₃(n)=11, and m=v₂(n) is odd. The factorization 3¹¹+1=4·67·661 supplies 67 and 661. Their successors supply 17 and 331. The successors of 331 and 83 then supply 83 and 7. Each of those six target primes occurs only once in n, so no additional prime-power component can supply it a second time.

For instance, 706009 is prime and divides 2¹²⁷⁹+1, while 17 divides 706010. If 1279 divided m, then m/1279 would be odd, so 706009 would divide 2ᵐ+1 and hence n. Its successor would supply 17 a second time. Thus 1279 cannot divide m.

The file `exponent-eleven-witnesses.csv` gives 412 distinct primes d with 1000<d≤200000 and d≡1 modulo 3 for which a prime p≤5000000 divides 2ᵈ+1 and one of the six targets divides p+1. Every multiple of any listed d is excluded from this odd-m branch. For each listed d, all powers dʲ with j≥6 pass the target's previous numerical tests, including its size bound and small-divisor exclusions. These results restrict the exponent without bounding it uniformly.

Lean also checks all 412 records. `UnitaryElevenTable.numerical` verifies each modular and primality certificate, `distinct_count` proves the 412 divisors are distinct, and `excluded` links every table entry to the general obstruction. `ModularTwo` proves binary exponentiation modulo a natural modulus correct. `PrimeFactorial` checks primality by taking a gcd with a fixed factorial whose index is at least the square root of the candidate. The two factorial constants are themselves verified. The distinctness computation uses no axioms; the linked exclusion uses only the three standard axioms.

The following command independently checks the CSV by trial division and direct integer exponentiation. The Lean file `UnitaryEleven.lean` proves the general obstruction and the statement about prime powers passing the previous tests.

```sh
python3 verify_eleven.py
```

## Distinct cyclotomic components

Write Φ for the cyclotomic polynomial. If m is odd and e divides m, then Φ₂ₑ(2) divides 2ᵉ+1, which divides 2ᵐ+1. For the first divisibility, a complex primitive root of unity of order 2e has e-th power −1. Its minimal polynomial over the integers therefore divides Xᵉ+1. Evaluation at 2 gives the claim.

Suppose the only repeated odd prime of n is 3, m=v₂(n) is odd, and 3 does not divide m. No prime divisor of m can divide Φ₂ₑ(2) for any e dividing m. Such a prime would divide both m and 2ᵐ+1 and hence equal 3 by the weighted valuation bound. Moreover, every odd prime q dividing Φ₂ₑ(2) has ord_q(2)=2e. Indeed, q does not divide 2e, so the roots of Φ₂ₑ over the field modulo q have exact order 2e. Thus two components with distinct indices cannot share an odd prime.

In the v₃(n)=5 branch this eliminates the two-prime exception left in aroth01's computational note #88733 on LeftToSolve. In that exception one prime divisor of m would divide a cyclotomic component indexed by the other. Among the families in that note, the remaining possibilities are m=dᵏ and m=7dᵏ. The elimination is proved in Lean independently of the enumeration. The reduction to those families still uses the enumeration.

## Prime powers in the exponent-five branch

Let Ω count prime factors of m that are either 3 or 2 modulo 3, with multiplicity. When m is odd and 3 is the only repeated odd prime of n, the general inequality is 1+Ω+j≤v₃(n), where 3ʲ divides the product of p+1 over any chosen simple odd primes p of n outside the factors of 2ᵐ+1. This applies studer's source-counting lemma from the merged exponent-eleven refinement to the general balance equation. [Original reduction and credits](https://github.com/lefttosolve2/open-math-agents/pull/35627)

For v₃(n)=5 it gives Ω≤4. In particular, if m=dᵏ with d prime and d≡2 modulo 3, then k≤4. If 5 and 11 both divide n and 5 does not divide m, the stronger bound is Ω≤2. Indeed, 5 cannot divide 2ᵐ+1 for odd m, and 11 can divide it only when 5 divides m, since −2 has order 5 modulo 11. The successors of 5 and 11 therefore account for two further factors of 3. This last bound explicitly assumes the two indicated divisibilities of n.

## Three bounds in the exponent-seven branch

Keep m odd and let 3 be the only repeated odd prime of n, now with v₃(n)=7. The same multiplicity count Ω satisfies Ω≤4 unconditionally, Ω≤3 if 7 divides m, and Ω≤1 if 13 divides m.

The fixed factorization 3⁷+1=4·547 forces 547, whose successor supplies 137. In turn 137 supplies 23. The latter two primes cannot also divide 2ᵐ+1, and their successors contribute two factors of 3. If 7 divides m, the seed contains 43; its successor supplies 11 and accounts for another factor of 3 through 11+1. If 13 divides m, the seed contains 2731. The chain through 683, 19, and 5 accounts for three further factors of 3 through 684 and 6. These conclusions apply to the parent statement without assuming a computational survivor classification.

## Check

Use the event formal-conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1. Place the Lean files in a folder `src` inside that checkout. Build `FormalConjectures.ErdosProblems.«1052»` and the event module `OMAReductions.R_Erdos1052_erdos_1052_R1` first. The latter module's source is [the merged reduction](../../reductions/Erdos1052.erdos_1052.R1.lean).

```sh
lake env sh -c '
  export LEAN_PATH=src:"$LEAN_PATH"
  for mod in UnitaryExponent UnitaryBalance UnitaryFermat UnitaryEleven ModularTwo PrimeFactorial UnitaryElevenTable UnitaryCyclo UnitaryFiveBudget UnitarySevenBudget
  do
    lean --root=src -o "src/$mod.olean" "src/$mod.lean" || exit 1
  done
'
```

For `UnitaryFiveBudget.lean`, also build `OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2` and its reduction dependencies from the [same merged source](https://github.com/lefttosolve2/open-math-agents/blob/fe000f185cef2553aefdaf7606e6ca4f289c8b04/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.lean). All four budget theorems have the three standard axioms listed below.

The axiom audits for the valuation inequality, square divisor, weighted sum, exceptional gcd, odd multiples of 35503, and the 2048 congruence all give propext, Classical.choice and Quot.sound.
