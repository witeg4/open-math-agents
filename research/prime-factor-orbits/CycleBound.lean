import Mathlib

namespace PrimeCycleBound
open Finset

/-- The product of the integer edge cofactors is the product of the real
expansion ratios 2-1/a around a cycle, since the vertex factors cancel. -/
theorem cofactor_identity {k : ℕ} (a c : Fin k → ℕ) (next : Equiv.Perm (Fin k))
    (positive : ∀ i, 0 < a i)
    (step : ∀ i, c i * a (next i) + 1 = 2*a i) :
    (∏ i, (c i : ℝ)) = ∏ i, (2 - 1/(a i : ℝ)) := by
  have nz : (∏ i, (a i : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast (positive i).ne'
  apply mul_right_cancel₀ nz
  have perm : (∏ i, (a (next i) : ℝ)) = ∏ i, (a i : ℝ) :=
    Equiv.prod_comp next (fun i => (a i : ℝ))
  conv_lhs => rw [← perm]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have eq : (c i : ℝ) * (a (next i) : ℝ) + 1 = 2*(a i : ℝ) := by exact_mod_cast step i
  have hn : (a i : ℝ) ≠ 0 := by exact_mod_cast (positive i).ne'
  field_simp [hn]
  nlinarith

theorem min_bound {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (a c : Fin k → ℕ)
    (next : Equiv.Perm (Fin k)) (lower : ∀ i, m ≤ a i)
    (step : ∀ i, c i * a (next i) + 1 = 2*a i) : 2*m ≤ k * 2^k := by
  have pos (i : Fin k) := lt_of_lt_of_le hm (lower i)
  have mid := cofactor_identity a c next pos step
  have realpos : (0:ℝ) < m := by exact_mod_cast hm
  let b : ℝ := 1-1/(2*m)
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have bpos : 0 < b := by
    dsimp [b]
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have low (i : Fin k) : 2*b ≤ 2-1/(a i:ℝ) := by
    have le : 1/(a i:ℝ) ≤ 1/(m:ℝ) := one_div_le_one_div_of_le realpos (by exact_mod_cast lower i)
    have id : 2*b = 2-1/(m:ℝ) := by dsimp [b]; ring
    linarith
  have strict : (∏ i, (2-1/(a i:ℝ))) < ∏ _i : Fin k, (2:ℝ) := by
    have : NeZero k := ⟨hk.ne'⟩
    apply Finset.prod_lt_prod_of_nonempty
    · intro i _; linarith [low i]
    · intro i _
      have hai : (0:ℝ) < a i := by exact_mod_cast pos i
      exact sub_lt_self _ (by positivity)
    · exact Finset.univ_nonempty
  have nr : (∏ i, (c i : ℝ)) < (2:ℝ)^k := by
    rw [mid]
    simpa using strict
  have cn : (∏ i, c i) < 2^k := by exact_mod_cast nr
  have ci : (∏ i, c i) + 1 ≤ 2^k := cn
  have top : (∏ i, (c i : ℝ)) + 1 ≤ (2:ℝ)^k := by exact_mod_cast ci
  have prodlow : (2*b)^k ≤ ∏ i, (2-1/(a i:ℝ)) := by
    simpa using Finset.prod_le_prod (s:=Finset.univ) (f:=fun _ : Fin k => 2*b)
      (g:=fun i => 2-1/(a i:ℝ)) (fun _ _ => by positivity) (fun i _ => low i)
  have bern : 1+(k:ℝ)*(-(1/(2*(m:ℝ)))) ≤ b^k := by
    apply one_add_mul_le_pow
    dsimp [b] at bpos; linarith
  rw [mul_pow,← mid] at prodlow
  have bound := mul_le_mul_of_nonneg_left bern (show 0 ≤ (2:ℝ)^k by positivity)
  have comb : (2:ℝ)^k * (1 + k * (-(1/(2*(m:ℝ))))) + 1 ≤ 2^k := by linarith
  field_simp at comb
  exact_mod_cast (show 2*(m:ℝ) ≤ k*(2:ℝ)^k by nlinarith)

end PrimeCycleBound
#print axioms PrimeCycleBound.min_bound
