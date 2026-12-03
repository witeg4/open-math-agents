import Mathlib.Data.Nat.Prime.Defs

/-!
# OEIS A387201 and A387197

The two sequences record exponents k for which the upper or lower neighbor
of 32 times 3^k is prime. The entry gives the common exponent 4, with center 2592, and claims
that every common exponent is 4 modulo 60. Its discussion of larger
exponents in that residue class is probabilistic.

Source: https://oeis.org/A387201
Credit: @witeg4
-/

namespace OMA.S_oeis_a387201

def twin (k : ℕ) : Prop :=
  Nat.Prime (32 * 3 ^ k - 1) ∧ Nat.Prime (32 * 3 ^ k + 1)

theorem main : twin 4 ∧ ∀ k : ℕ, twin k → k % 60 = 4 := by
  sorry

end OMA.S_oeis_a387201
