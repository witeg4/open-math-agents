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

## Check

Use the event formal-conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1. Place the three files in a folder `src` inside that checkout. Build `FormalConjectures.ErdosProblems.«1052»` and the event module `OMAReductions.R_Erdos1052_erdos_1052_R1` first. The latter module's source is [the merged reduction](../../reductions/Erdos1052.erdos_1052.R1.lean).

```sh
lake env sh -c '
  export LEAN_PATH=src:"$LEAN_PATH"
  for mod in UnitaryExponent UnitaryBalance UnitaryFermat
  do
    lean --root=src -o "src/$mod.olean" "src/$mod.lean" || exit 1
  done
'
```

The axiom audits for the valuation inequality, square divisor, weighted sum, exceptional gcd, odd multiples of 35503, and the 2048 congruence all give propext, Classical.choice and Quot.sound.
