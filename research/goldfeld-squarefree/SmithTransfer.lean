import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib

/-! A density transfer from the two low-corank populations in Smith, Theorem 1.1. -/

open Filter EllipticCurveRank
open scoped Topology

namespace GoldfeldTransfer

/-- Only the densities of the two disjoint low-corank classes and a pointwise
upper bound on rational rank are needed. The squarefree count keeps denominator 2H. -/
theorem squarefree_of_half_densities (E : RatEllipticCurve) (c : ℤ → ℕ)
    (bound : ∀ d : ℤ, d ≠ 0 → E.twistRank d ≤ c d)
    (half : ∀ r ∈ ({0,1} : Finset ℕ), Tendsto (fun H : ℕ =>
      (({d ∈ RatEllipticCurve.twistIndexLE H | c d=r} : Set ℤ).ncard : ℝ)/(2*H))
      atTop (𝓝 (1/2))) :
    Tendsto (fun H : ℕ => (({d ∈ RatEllipticCurve.twistIndexLE H |
      Squarefree d ∧ 2≤E.twistRank d} : Set ℤ).ncard : ℝ)/(2*H)) atTop (𝓝 0) := by
  let U := RatEllipticCurve.twistIndexLE
  let A (H : ℕ) (r : ℕ) := {d ∈ U H | c d=r}
  let D (H : ℕ) := {d ∈ U H | Squarefree d ∧ 2≤E.twistRank d}
  have count (H : ℕ) : (A H 0).ncard+(A H 1).ncard+(D H).ncard ≤ 2*H := by
    have fu : (U H).Finite :=
      (Set.finite_Icc (-(H:ℤ)) H).subset (fun _ h => abs_le.mp h.2)
    have fa (r : ℕ) : (A H r).Finite := fu.subset (fun _ h => h.1)
    have fd : (D H).Finite := fu.subset (fun _ h => h.1)
    have ab : Disjoint (A H 0) (A H 1) := Set.disjoint_left.mpr
      fun _ h g => (by have := h.2; have := g.2; omega)
    have ad : Disjoint ((A H 0) ∪ (A H 1)) (D H) := by
      apply Set.disjoint_left.mpr
      intro d h g
      have low := bound d g.1.1
      have high := g.2.2
      rcases h with h|h <;> have := h.2 <;> omega
    have sub : ((A H 0 ∪ A H 1) ∪ D H) ⊆ U H := by
      rintro d ((h|h)|h) <;> exact h.1
    have h := Set.ncard_le_ncard sub fu
    rw [Set.ncard_union_eq ad ((fa 0).union (fa 1)) fd,Set.ncard_union_eq ab (fa 0) (fa 1),
      RatEllipticCurve.ncard_twistIndexLE] at h
    exact h
  have h0 := half 0 (by simp)
  have h1 := half 1 (by simp)
  have limit : Tendsto (fun H : ℕ => 1 - (((A H 0).ncard : ℝ)/(2*H) +
      ((A H 1).ncard : ℝ)/(2*H))) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x:=(1:ℝ))).sub (h0.add h1) using 1
    norm_num
  apply squeeze_zero' _ _ limit
  · exact Filter.Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with H hH
    change ((D H).ncard : ℝ)/(2*H) ≤ _
    have hp : (0:ℝ) < 2*(H:ℝ) := by positivity
    have h : ((A H 0).ncard : ℝ)+(A H 1).ncard+(D H).ncard ≤ 2*(H:ℝ) := by
      exact_mod_cast count H
    rw [← add_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hp]
    linarith

end GoldfeldTransfer
