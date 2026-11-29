import Mathlib

/-! The numerical consequence of the top-genus Harer–Zagier recurrence. -/

namespace RootedMaps

/-- Product of the first m positive odd integers. -/
def oddProduct (m : ℕ) : ℕ := ∏ j ∈ Finset.range m, (2 * j + 1)

theorem odd_succ (m : ℕ) : oddProduct (m + 1) = oddProduct m * (2 * m + 1) := by
  simp only [oddProduct, Finset.prod_range_succ]

theorem factorial_split (m : ℕ) :
    (2 * m).factorial = (2 ^ m * m.factorial) * oddProduct m := by
  induction m with
  | zero => simp [oddProduct]
  | succ m ih =>
    rw [show 2 * (m+1) = (2*m+1)+1 by ring, Nat.factorial_succ (2*m+1),
      Nat.factorial_succ (2*m), ih, odd_succ, pow_succ, Nat.factorial_succ m]
    ring

/-- The recurrence and the value of the empty map determine both closed formulas. -/
theorem formulas (a : ℕ → ℕ) (base : a 0 = 1)
    (step : ∀ n, (2*n+3) * a (n+1) = (2*n+1) * (4*n+1) * (4*n+3) * a n) (n : ℕ) :
    a n * (2*n+1) = oddProduct (2*n) ∧
    a n * (2^(2*n) * (2*n+1).factorial) = (4*n).factorial := by
  have odd_formula (k : ℕ) : a k * (2*k+1) = oddProduct (2*k) := by
    induction k with
    | zero => simp [base, oddProduct]
    | succ k ih =>
      calc
        a (k+1) * (2*(k+1)+1) = (2*k+3) * a (k+1) := by ring
        _ = (2*k+1) * (4*k+1) * (4*k+3) * a k := step k
        _ = (a k * (2*k+1)) * (4*k+1) * (4*k+3) := by ring
        _ = oddProduct (2*(k+1)) := by
          rw [ih, show 2*(k+1)=(2*k+1)+1 by ring, odd_succ (2*k+1), odd_succ (2*k)]
          ring
  refine ⟨odd_formula n, ?_⟩
  calc
    a n * (2^(2*n) * (2*n+1).factorial) =
      (2^(2*n) * (2*n).factorial) * (a n * (2*n+1)) := by rw [Nat.factorial_succ]; ring
    _ = (2*(2*n)).factorial := by
      rw [odd_formula]
      exact (factorial_split (2*n)).symm
    _ = (4*n).factorial := by congr 1 <;> ring

#print axioms RootedMaps.formulas

end RootedMaps
