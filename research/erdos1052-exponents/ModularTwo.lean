import Mathlib.Tactic

namespace ModularTwo

/-- Binary exponentiation with reduction after every product. -/
def value (p n : ℕ) : ℕ :=
  if hn : n=0 then 1%p else
    let x := value p (n/2)
    ((x*x)%p * (if n%2=0 then 1 else 2))%p
termination_by n
decreasing_by omega

theorem correct (p n : ℕ) : value p n = (2:ℕ)^n%p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [value]
    split
    next z => simp [z]
    next nz =>
      have half : n/2<n := by omega
      rw [ih _ half]
      have sq : (2^(n/2)%p * (2^(n/2)%p))%p = (2^(n/2)*2^(n/2))%p :=
        (Nat.mul_mod _ _ _).symm
      dsimp only
      rw [sq, Nat.mod_mul_mod]
      have unit : (if n%2=0 then 1 else 2) = (2:ℕ)^(n%2) := by
        split
        next h => simp [h]
        next h =>
          have : n%2=1 := by omega
          simp [this]
      rw [unit, ← pow_add, ← pow_add]
      congr 2
      omega
end ModularTwo
