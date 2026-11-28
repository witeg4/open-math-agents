import RothWindowProfiles
import Erdos142EnergyTypical

/-! Consequence for the ordered pair-sum energy from TexanJimBo's
Erdos142Energy and Erdos142EnergyTypical (desk notes 185463 and following).
Reuses the pointwise lowEnergy_subset implication. -/
namespace RothWindowEnergy
open Finset Filter RothWindowProfiles Erdos142Energy
open scoped Topology

open Classical in
noncomputable def lowWindow (q s m : ℕ) (η : ℝ) : Finset ℕ :=
  (range m).filter fun i ↦ ∃ A : Finset ℕ, A⊆range (q^(s+i)) ∧ ThreeAPFree (A:Set ℕ) ∧
    A.card=Erdos142.r 3 (q^(s+i)) ∧
      (q^(s+i):ℕ)*energy A (q^(s+i)) < (2/3-η)*(A.card:ℝ)^4

/-- Every shifted logarithmic-window sequence has density-zero exponents
admitting an extremizer with normalized ordered additive energy below
2/3 minus any positive tolerance. -/
theorem translated_energy_density_zero {q : ℕ} (hq : 2≤q) {η : ℝ} (hη : 0<η)
    (s : ℕ → ℕ) : Tendsto (fun m : ℕ ↦ ((lowWindow q (s m) m η).card:ℝ)/m)
      atTop (𝓝 0) := by
  classical
  let ε := min 1 (η/4)
  have he : 0<ε := lt_min (by norm_num) (by positivity)
  have he1 : ε≤1 := min_le_left ..
  have eps : 4*ε ≤ η := by have h : ε≤η/4 := min_le_right ..; linarith
  have incl (m : ℕ) : lowWindow q (s m) m η ⊆ badWindow q (s m) m ε := by
    intro i hi
    obtain ⟨imem,A,sub,free,opt,fail⟩ := mem_filter.mp hi
    let j := s m+i
    have fail' : (q^j:ℕ)*energy A (q^j) < (2/3-4*ε)*(A.card:ℝ)^4 :=
      fail.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have member : j∈lowEnergyScales q (j+1) ε :=
      mem_filter.mpr ⟨mem_range.mpr j.lt_succ_self, A,sub,free,opt,fail'⟩
    have bad := (mem_filter.mp (lowEnergy_subset q (j+1) hq ε member)).2
    apply mem_filter.mpr
    refine ⟨imem,?_⟩
    change RothScales.BadProfile q j 0 ε
    simpa only [RothScales.BadProfile,Nat.add_zero,Erdos142.r,
        OMA.Bridge142.maxCard_three_eq_rothNumberNat] using bad
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (translated_profile_density_zero hq he he1 s)
  · exact Eventually.of_forall fun m ↦ by positivity
  · exact Eventually.of_forall fun m ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_card (incl m)) (Nat.cast_nonneg m)

#print axioms translated_energy_density_zero
end RothWindowEnergy
