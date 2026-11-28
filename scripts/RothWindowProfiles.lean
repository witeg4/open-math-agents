import RankinWindows
import TypicalScales

/-! Translated-window extension of RothScales.BadProfile from sturdy4days's
TypicalScales.lean (72a392c3335978467df877866cb11f82674adba6). The
pointwise prefix argument uses their profile_bound. -/
namespace RothWindowProfiles
open Finset Filter Real RothScales
open scoped Topology

private lemma loss_eq (q j h : ℕ) : RankinWindows.loss 3 q j h = RothScales.loss q j h := by
  simp only [RankinWindows.loss,RothScales.loss,RankinFive.r,OMA.Bridge142.maxCard_three_eq_rothNumberNat]

private lemma bad_implies_loss {q j h : ℕ} (hq : 2≤q) {ε : ℝ}
    (he : 0<ε) (he1 : ε≤1) (mesh : 1/(q:ℝ)^h ≤ ε/4)
    (bad : BadProfile q j h ε) : ε/4 ≤ RankinWindows.loss 3 q j h := by
  rw [loss_eq]
  by_contra! good
  have small : (RothScales.loss q j h+1/(q:ℝ)^h)/(1-RothScales.loss q j h) ≤ ε := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr good.le)]
  obtain ⟨n,hn,violation⟩ := bad
  let N := q^(j+h)
  have estimate (x : ℝ) (top : x≤rothNumberNat n)
      (rest : (rothNumberNat N:ℝ)-x≤rothNumberNat (N-n)) :
      |x/rothNumberNat N-(n:ℝ)/(q:ℝ)^(j+h)| ≤ ε := (profile_bound hq hn top rest).trans small
  rcases violation with extremal | ⟨S,sub,free,opt,violation⟩
  · have cap := rothNumberNat_add_le n (N-n)
    rw [Nat.add_sub_of_le hn] at cap
    have capR : (rothNumberNat N:ℝ) ≤ rothNumberNat n+rothNumberNat (N-n) := by exact_mod_cast cap
    exact extremal.not_ge (estimate _ le_rfl (by linarith))
  · let L := S ∩ range n
    let T := S \ range n
    have left : L.card ≤ rothNumberNat n :=
      (free.mono (fun _ hx ↦ (mem_inter.mp hx).1 : (L:Set ℕ)⊆S)).le_addRothNumber inter_subset_right
    have incl : T⊆Ico n N := by
      intro x hx
      obtain ⟨inside,after⟩ := mem_sdiff.mp hx
      exact mem_Ico.mpr ⟨by simpa using after,mem_range.mp (sub inside)⟩
    have right := (free.mono (fun _ hx ↦ (mem_sdiff.mp hx).1 : (T:Set ℕ)⊆S)).le_addRothNumber incl
    rw [addRothNumber_Ico] at right
    have sum : T.card+L.card=S.card := by
      dsimp [T,L]; simpa [Finset.inter_comm] using card_sdiff_add_card_inter S (range n)
    have bound : S.card ≤ rothNumberNat (N-n)+L.card := by omega
    have br : (S.card:ℝ) ≤ rothNumberNat (N-n)+L.card := by exact_mod_cast bound
    have rest : (rothNumberNat N:ℝ)-L.card ≤ rothNumberNat (N-n) := by rw [← opt]; linarith
    exact violation.not_ge (estimate _ (by exact_mod_cast left) rest)

open Classical in
noncomputable def badWindow (q s m : ℕ) (ε : ℝ) : Finset ℕ :=
  (range m).filter fun j ↦ BadProfile q (s+j) 0 ε

theorem shifted_profile_count {q h : ℕ} (hq : 2≤q) {ε : ℝ}
    (he : 0<ε) (he1 : ε≤1) (mesh : 1/(q:ℝ)^h ≤ ε/4) (s m : ℕ) :
    (badWindow q s m ε).card ≤ h+(RankinWindows.exceptions 3 q s m h (ε/4)).card := by
  classical
  let E := RankinWindows.exceptions 3 q s m h (ε/4)
  have sub : badWindow q s m ε ⊆ range h ∪ E.image (fun i ↦ i+h) := by
    intro j hj
    obtain ⟨jm,bad⟩ := mem_filter.mp hj
    by_cases short : j<h
    · exact mem_union_left _ (mem_range.mpr short)
    · let i := j-h
      have add : i+h=j := Nat.sub_add_cancel (by omega)
      have eq : s+j=(s+i)+h := by omega
      have shifted : BadProfile q (s+i) h ε := by
        change BadProfile q (s+j) 0 ε at bad
        simpa only [BadProfile,Nat.add_zero,eq] using bad
      have less : i < m := by have := mem_range.mp jm; omega
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr
        ⟨mem_range.mpr less,bad_implies_loss hq he he1 mesh shifted⟩,add⟩)
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ (range h).card+(E.image (fun i ↦ i+h)).card := card_union_le ..
    _ ≤ h+E.card := by rw [card_range]; exact Nat.add_le_add_left card_image_le h

/-- Every choice of the start of the logarithmic window has density-zero
prefix exceptions, simultaneously over all prefixes and all extremizers. -/
theorem translated_profile_density_zero {q : ℕ} (hq : 2≤q) {ε : ℝ}
    (he : 0<ε) (he1 : ε≤1) (s : ℕ → ℕ) :
    Tendsto (fun m : ℕ ↦ ((badWindow q (s m) m ε).card:ℝ)/m) atTop (𝓝 0) := by
  obtain ⟨h,large⟩ := exists_nat_gt (4/ε)
  have qh : (h:ℝ) ≤ (q:ℝ)^h := by exact_mod_cast (Nat.lt_pow_self (show 1<q by omega)).le
  have pos : 0<(q:ℝ)^h := pow_pos (by exact_mod_cast (show 0<q by omega)) _
  have mesh : 1/(q:ℝ)^h ≤ ε/4 := by
    apply (div_le_iff₀ pos).mpr
    have := (div_lt_iff₀ he).mp (large.trans_le qh)
    linarith
  have base := RankinWindows.uniform_density_zero (k := 3) le_rfl hq s h (show 0<ε/4 by positivity)
  have inv : Tendsto (fun m : ℕ ↦ (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have high := (inv.const_mul (h:ℝ)).add base
  simp only [mul_zero,zero_add] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
  · exact Eventually.of_forall fun m ↦ by positivity
  · apply Eventually.of_forall
    intro m
    have bound : ((badWindow q (s m) m ε).card:ℝ) ≤
        (h:ℝ)+(RankinWindows.exceptions 3 q (s m) m h (ε/4)).card := by
      exact_mod_cast shifted_profile_count hq he he1 mesh (s m) m
    simpa only [add_div,div_eq_mul_inv,add_mul] using div_le_div_of_nonneg_right bound (Nat.cast_nonneg m)

#print axioms shifted_profile_count
#print axioms translated_profile_density_zero
end RothWindowProfiles
