import Mathlib

namespace HorizontalStrip
open Set Metric

/-- A row of grid points along the real interval from -2 to 2. -/
noncomputable def center (n : ℕ) (j : Fin (4*n+1)) : ℂ := ((j.val : ℝ)/n-2 : ℝ)

theorem cover {n : ℕ} (hn : 0 < n) {z : ℂ} (hx : |z.re| ≤ 2) (hy : |z.im| ≤ 1/(n:ℝ)) :
    z ∈ ⋃ j : Fin (4*n+1), closedBall (center n j) (2/(n:ℝ)) := by
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  let t := (z.re+2)*n
  have ht : 0 ≤ t := mul_nonneg (by linarith [(abs_le.mp hx).1]) nr.le
  have ht' : t ≤ 4*(n:ℝ) := mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hx).2]) nr.le
  let j : Fin (4*n+1) := ⟨⌊t⌋₊, by apply (Nat.floor_lt ht).mpr; push_cast; linarith⟩
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  have hf : (j.val:ℝ) ≤ t := Nat.floor_le ht
  have hg : t < (j.val:ℝ)+1 := Nat.lt_floor_add_one t
  change dist z (center n j) ≤ _
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [center, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have low : 0 ≤ z.re - (j.val/n-2) := by
    have := (div_le_iff₀ nr).mpr hf
    linarith
  rw [abs_of_nonneg low]
  have diff : z.re - (j.val/n-2) ≤ 1/(n:ℝ) := by
    apply (le_div_iff₀ nr).mpr
    dsimp [t] at hg
    field_simp [nr.ne'] at * <;> nlinarith
  convert add_le_add diff hy using 1 <;> ring

theorem cost {n : ℕ} (hn : 0 < n) :
    (∑ _j : Fin (4*n+1), (2/(n:ℝ))^2) ≤ 20/(n:ℝ) := by
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp
  nlinarith

end HorizontalStrip
#print axioms HorizontalStrip.cover
#print axioms HorizontalStrip.cost
