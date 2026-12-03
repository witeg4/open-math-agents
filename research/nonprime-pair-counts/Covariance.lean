import Mathlib

namespace NonprimePairs
open Finset
open scoped BigOperators

/-- Pair a residue class with its negative inside one of the two populations. -/
theorem block_bound {ι : Type*} [Fintype ι] (v : ι → ℝ) (e : ι ≃ ι)
    (lo hi μ : ℝ) (bounds : ∀ i, lo ≤ v i ∧ v i ≤ hi)
    (mean : ∑ i, v i = Fintype.card ι * μ) :
    (Fintype.card ι : ℝ) * (μ^2 - (hi-lo)^2/4) ≤ ∑ i, v i * v (e i) := by
  have point (i : ι) :
      μ * (v i + v (e i)) - μ^2 - (hi-lo)^2/4 ≤ v i * v (e i) := by
    obtain ⟨hl,hh⟩ := bounds i
    obtain ⟨hl',hh'⟩ := bounds (e i)
    nlinarith [sq_nonneg (v i + v (e i) - 2*μ),
      mul_nonneg (show 0 ≤ (hi-lo)-(v i-v (e i)) by linarith)
        (show 0 ≤ (hi-lo)+(v i-v (e i)) by linarith)]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  have perm : ∑ i, v (e i) = ∑ i, v i := e.sum_comp v
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, perm,
    mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  linarith only [sum]

/-- Variance between populations compensates for possible sign imbalance within them. -/
theorem two_blocks (a b U D A B R T : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hA : a*(U^2-R^2/4) ≤ A) (hB : b*(D^2-T^2/4) ≤ B)
    (margin : (a+b)*(a*R^2/4+b*T^2/4) ≤ a*b*(D-U)^2) :
    (a*U+b*D)^2 ≤ (a+b)*(A+B) := by
  have h := mul_le_mul_of_nonneg_left (add_le_add hA hB) (by linarith : 0 ≤ a+b)
  nlinarith only [h,margin]

/-- The conservative constants for q=p^r ≤ 1200, p ≤ 199. -/
theorem numerical_margin (p L : ℝ) (hp : 3 ≤ p) (hP : p ≤ 199) (hL : 3000 ≤ L) :
    (7*L/50)^2/4 + 1 ≤ (L-3)^2/p := by
  apply (le_div_iff₀ (by linarith : 0<p)).mpr
  calc
    ((7*L/50)^2/4+1)*p ≤ ((7*L/50)^2/4+1)*199 :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ (L-3)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ L-3000 by linarith)
        (show 0 ≤ L+3000 by linarith)]

#print axioms block_bound
#print axioms two_blocks
#print axioms numerical_margin
end NonprimePairs
