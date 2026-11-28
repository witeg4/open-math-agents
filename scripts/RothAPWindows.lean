import RothWindowProfiles

/-! Discrepancy for every arithmetic progression inside [0,N), with no bound on
the common difference. The affine-window cap follows sturdy4days's TypicalScales. -/
namespace RothAPWindows
open Finset Filter RothScales
open scoped Topology

private lemma cap {A : Finset ℕ} (free : ThreeAPFree (A : Set ℕ))
    (a : ℕ) {d : ℕ} (pos : 0<d) (L : ℕ) : (A ∩ window a d L).card ≤ rothNumberNat L := by
  let T := (range L).filter (fun t => a+t*d ∈ A)
  have inj : Function.Injective (fun t : ℕ => a+t*d) := by
    intro i j eq; exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel eq)
  have image : T.image (fun t => a+t*d) = A ∩ window a d L := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp ht).2,mem_image.mpr ⟨t,(mem_filter.mp ht).1,rfl⟩⟩
    · intro hx
      obtain ⟨ha,hw⟩ := mem_inter.mp hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,ha⟩,rfl⟩
  rw [← image,card_image_of_injective _ inj]
  apply ThreeAPFree.le_rothNumberNat T _ (fun _ ht => mem_range.mp (mem_filter.mp ht).1) rfl
  intro u hu v hv w hw eq
  apply inj
  apply free (mem_filter.mp hu).2 (mem_filter.mp hv).2 (mem_filter.mp hw).2
  linear_combination d*eq

/-- The complement of a window of length l+1 is covered by two exterior
intervals and d−1 translates of the window of length l. -/
private lemma complement_card (A : Finset ℕ) {N a d l : ℕ}
    (hA : A ⊆ range N) (hd : 0<d) (fits : a+l*d<N) :
    A.card ≤ (A ∩ window a d (l+1)).card +
      (A ∩ window 0 1 a).card + (A ∩ window (a+l*d+1) 1 (N-(a+l*d+1))).card +
      ∑ i ∈ range (d-1), (A ∩ window (a+(i+1)) d l).card := by
  classical
  let P := A ∩ window a d (l+1)
  let B := A ∩ window 0 1 a
  let C := A ∩ window (a+l*d+1) 1 (N-(a+l*d+1))
  let F := fun i ↦ A ∩ window (a+(i+1)) d l
  have incl : A ⊆ ((P ∪ B) ∪ C) ∪ (range (d-1)).biUnion F := by
    intro x hx
    have xn := mem_range.mp (hA hx)
    by_cases early : x<a
    · apply mem_union_left; apply mem_union_left; apply mem_union_right
      exact mem_inter.mpr ⟨hx,mem_image.mpr ⟨x,mem_range.mpr early,by simp⟩⟩
    by_cases late : a+l*d<x
    · apply mem_union_left; apply mem_union_right
      exact mem_inter.mpr ⟨hx,mem_image.mpr ⟨x-(a+l*d+1),mem_range.mpr (by omega),by simp; omega⟩⟩
    let y := x-a
    have form : y % d + y / d * d = y := by simpa [Nat.mul_comm] using Nat.mod_add_div y d
    have top : y ≤ l*d := by dsimp [y]; omega
    have quo : y/d ≤ l := by
      by_contra! above
      have more := Nat.mul_le_mul_right d (show l+1≤y/d by omega)
      rw [Nat.add_mul,one_mul] at more
      omega
    by_cases zero : y%d=0
    · apply mem_union_left; apply mem_union_left; apply mem_union_left
      exact mem_inter.mpr ⟨hx,mem_image.mpr ⟨y/d,mem_range.mpr (by omega),by dsimp [y] at *; omega⟩⟩
    have strict : y/d<l := by
      by_contra! bound
      have eq : y/d=l := by omega
      rw [eq] at form
      omega
    have rem := Nat.mod_lt y hd
    apply mem_union_right
    apply mem_biUnion.mpr
    exact ⟨y%d-1,mem_range.mpr (by omega),mem_inter.mpr ⟨hx,mem_image.mpr
      ⟨y/d,mem_range.mpr strict,by dsimp [y] at *; omega⟩⟩⟩
  calc
    _ ≤ _ := card_le_card incl
    _ ≤ _ := card_union_le ..
    _ ≤ _ := Nat.add_le_add (card_union_le ..) card_biUnion_le
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le P B) C.card) _

private lemma discrepancy_bounds {N a d l : ℕ} (A : Finset ℕ) (hA : A⊆range N)
    (hd : 0<d) (fits : a+l*d<N) {ε R : ℝ} (hp : 0<R) (mass : (A.card:ℝ)=R)
    (upper : ∀ u v b : ℕ, 0<v → b≤N → ((A ∩ window u v b).card:ℝ)≤((b:ℝ)/N+ε)*R) :
    let X := ((A ∩ window a d (l+1)).card:ℝ)/R
    let target := ((l:ℝ)+1)/N
    X-target ≤ ε ∧ target-X ≤ ((d:ℝ)+1)*ε := by
  dsimp only
  have lp : l ≤ l*d := by simpa using Nat.mul_le_mul_left l hd
  have size : l+1≤N := by omega
  have hi := upper a d (l+1) hd size
  push_cast at hi
  constructor
  · linarith only [(div_le_iff₀ hp).mpr hi]
  have cp := complement_card A hA hd fits
  have cpR : (A.card:ℝ) ≤ ((A∩window a d (l+1)).card:ℝ) +
      (A∩window 0 1 a).card + (A∩window (a+l*d+1) 1 (N-(a+l*d+1))).card +
      ∑ i ∈ range (d-1), ((A∩window (a+(i+1)) d l).card:ℝ) := by exact_mod_cast cp
  have tails := upper (a+l*d+1) 1 (N-(a+l*d+1)) (by decide) (Nat.sub_le ..)
  have head := upper 0 1 a (by decide) (by omega)
  have middle : ∑ i ∈ range (d-1), ((A∩window (a+(i+1)) d l).card:ℝ) ≤
      ((d-1:ℕ):ℝ)*(((l:ℝ)/N+ε)*R) := by
    calc
      _ ≤ ∑ _i ∈ range (d-1), (((l:ℝ)/N+ε)*R) :=
        sum_le_sum fun i _ ↦ upper (a+(i+1)) d l hd (by omega)
      _ = _ := by simp
  rw [Nat.cast_sub (show 1≤d by omega), Nat.cast_one] at middle
  rw [Nat.cast_sub (show a+l*d+1≤N by omega)] at tails
  push_cast at tails
  have np : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have identity : ((a:ℝ)/N+ε)*R +
      (((N:ℝ)-(a+l*d+1))/N+ε)*R + ((d:ℝ)-1)*(((l:ℝ)/N+ε)*R) =
      (1-((l:ℝ)+1)/N+((d:ℝ)+1)*ε)*R := by field_simp; ring
  have bound : (((l:ℝ)+1)/N-((d:ℝ)+1)*ε)*R ≤ (A∩window a d (l+1)).card := by
    rw [mass] at cpR
    nlinarith only [cpR,head,tails,middle,identity]
  linarith only [(le_div_iff₀ hp).mpr bound]

private lemma uniform_of_upper {N D a d l : ℕ} (A : Finset ℕ) (hA : A⊆range N)
    (hd : 0<d) (fit : a+l*d<N) (rA : (0:ℝ)<A.card) (hD : 1≤D) {ε η : ℝ}
    (eps : 0≤ε) (mesh : 2≤(D:ℝ)*η) (budget : ((D:ℝ)+1)*ε≤η)
    (upper : ∀ u v b : ℕ, 0<v → b≤N → ((A∩window u v b).card:ℝ) ≤ ((b:ℝ)/N+ε)*A.card) :
    |((A∩window a d (l+1)).card:ℝ)/A.card - ((l:ℝ)+1)/N|≤η := by
  have nr : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have estimates := discrepancy_bounds A hA hd fit rA rfl upper
  dsimp only at estimates
  have small : ε≤η := by nlinarith [mul_nonneg (Nat.cast_nonneg D : (0:ℝ)≤D) eps]
  have ok : |((A∩window a d (l+1)).card:ℝ)/A.card - ((l:ℝ)+1)/N|≤η := by
    apply abs_le.mpr
    refine ⟨?_,estimates.1.trans small⟩
    by_cases short : d≤D
    · have dr : (d:ℝ)≤D := by exact_mod_cast short
      nlinarith only [estimates.2,budget,mul_le_mul_of_nonneg_right dr eps]
    by_cases singleton : l=0
    · subst l
      have alt := discrepancy_bounds A hA (d:=1) (l:=0) (by decide) (by simpa using fit) rA rfl upper
      have eq : window a d 1=window a 1 1 := by simp [window]
      simp only [eq,Nat.cast_zero,zero_add,Nat.cast_one] at alt ⊢
      have dr : (1:ℝ)≤D := by exact_mod_cast hD
      nlinarith only [alt.2,budget,mul_le_mul_of_nonneg_right dr eps]
    have dl : d≤l*d := by simpa using Nat.mul_le_mul_right d (show 1≤l by omega)
    have geometric : (l+1)*d≤2*N := by rw [Nat.add_mul,one_mul]; omega
    have geo : ((l:ℝ)+1)*d ≤ 2*N := by exact_mod_cast geometric
    have dr : (D:ℝ)≤d := by exact_mod_cast (show D≤d by omega)
    have ηpos : 0≤η := eps.trans small
    have dη : 2≤(d:ℝ)*η := mesh.trans (mul_le_mul_of_nonneg_right dr ηpos)
    have bnd : ((l:ℝ)+1)/N ≤ η := by
      apply (div_le_iff₀ nr).mpr
      apply le_of_mul_le_mul_right (a:=(d:ℝ)) _ (by exact_mod_cast hd)
      nlinarith only [geo,mul_le_mul_of_nonneg_right dη nr.le]
    have nonneg : (0:ℝ)≤((A∩window a d (l+1)).card:ℝ)/A.card := by positivity
    linarith
  exact ok

/-- A scale with a discrepant arithmetic window, allowing arbitrary starts,
positive steps, and nonempty lengths. Empty windows have zero discrepancy. -/
def BadAP (q j : ℕ) (η : ℝ) : Prop :=
  ∃ (A : Finset ℕ) (a d l : ℕ), A ⊆ range (q^j) ∧ ThreeAPFree (A:Set ℕ) ∧
    A.card=rothNumberNat (q^j) ∧ 0<d ∧ a+l*d<q^j ∧
    η < |((A ∩ window a d (l+1)).card:ℝ)/A.card - ((l:ℝ)+1)/(q^j:ℕ)|

theorem badAP_implies_profile {q j D : ℕ} (hq : 2≤q) (hD : 1≤D) {ε η : ℝ}
    (eps : 0≤ε) (mesh : 2≤(D:ℝ)*η) (budget : ((D:ℝ)+1)*ε≤η) :
    BadAP q j η → BadProfile q j 0 ε := by
  rintro ⟨A,a,d,l,hA,free,opt,hd,fits,fail⟩
  by_contra good
  let N := q^j
  have np : 0<N := pow_pos (by omega) _
  have rp := rpos np
  have mass : (A.card:ℝ)=rothNumberNat N := by exact_mod_cast opt
  have rA : (0:ℝ)<A.card := by rwa [mass]
  have upper (u v b : ℕ) (hv : 0<v) (hb : b≤N) :
      ((A∩window u v b).card:ℝ) ≤ ((b:ℝ)/N+ε)*(A.card:ℝ) := by
    have prof : |(rothNumberNat b:ℝ)/rothNumberNat N-(b:ℝ)/N| ≤ ε := by
      by_contra! exceed
      apply good
      refine ⟨b,by simpa [N] using hb,Or.inl ?_⟩
      simpa [N] using exceed
    have localcap : ((A∩window u v b).card:ℝ) ≤ rothNumberNat b := by exact_mod_cast cap free u hv b
    rw [mass]
    apply localcap.trans
    apply (div_le_iff₀ rp).mp
    linarith only [(abs_le.mp prof).2]
  have fit : a+l*d<N := fits
  exact fail.not_ge (uniform_of_upper A hA hd fit rA hD eps mesh budget upper)

open Classical in
noncomputable def badAPWindow (q s m : ℕ) (η : ℝ) : Finset ℕ :=
  (range m).filter fun i ↦ BadAP q (s+i) η

/-- Uniformly over all translated intervals of exponents, the fraction
admitting even one discrepant arithmetic progression in one maximizer vanishes. -/
theorem translated_AP_density_zero {q : ℕ} (hq : 2≤q) {η : ℝ} (hη : 0<η)
    (s : ℕ → ℕ) : Tendsto (fun m : ℕ ↦ ((badAPWindow q (s m) m η).card:ℝ)/m) atTop (𝓝 0) := by
  classical
  obtain ⟨D,large⟩ := exists_nat_gt (2/η)
  have dr : (0:ℝ)<D := (by positivity : (0:ℝ)<2/η).trans large
  have dp : 0<D := by exact_mod_cast dr
  have mesh : 2≤(D:ℝ)*η := ((div_lt_iff₀ hη).mp large).le
  let ε := min 1 (η/((D:ℝ)+1))
  have ep : 0<ε := lt_min (by norm_num) (by positivity)
  have e1 : ε≤1 := min_le_left ..
  have budget : ((D:ℝ)+1)*ε≤η := by
    have := (le_div_iff₀ (show (0:ℝ)<D+1 by positivity)).mp (min_le_right 1 (η/((D:ℝ)+1)))
    linarith
  have incl (m : ℕ) : badAPWindow q (s m) m η ⊆ RothWindowProfiles.badWindow q (s m) m ε := by
    intro i hi
    obtain ⟨short,bad⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨short,badAP_implies_profile hq dp ep.le mesh budget bad⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (RothWindowProfiles.translated_profile_density_zero hq ep e1 s)
  · exact Eventually.of_forall fun _ ↦ by positivity
  · exact Eventually.of_forall fun m ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_card (incl m)) (Nat.cast_nonneg m)

#print axioms badAP_implies_profile
#print axioms translated_AP_density_zero

/-- The multiplicative slack τ allows every free set with r₃(N) ≤ (1+τ)|A|. -/
def NearBadAP (q j : ℕ) (τ η : ℝ) : Prop :=
  ∃ (A : Finset ℕ) (a d l : ℕ), A ⊆ range (q^j) ∧ ThreeAPFree (A:Set ℕ) ∧
    (rothNumberNat (q^j):ℝ)≤(1+τ)*A.card ∧ 0<d ∧ a+l*d<q^j ∧
    η < |((A ∩ window a d (l+1)).card:ℝ)/A.card - ((l:ℝ)+1)/(q^j:ℕ)|

theorem near_implies_profile {q j D : ℕ} (hq : 2≤q) (hD : 1≤D) {τ η : ℝ}
    (tp : 0<τ) (t1 : τ≤1) (mesh : 2≤(D:ℝ)*η) (budget : ((D:ℝ)+1)*(3*τ)≤η) :
    NearBadAP q j τ η → BadProfile q j 0 τ := by
  rintro ⟨A,a,d,l,hA,free,near,hd,fit,fail⟩
  by_contra good
  let N := q^j
  have np : 0<N := pow_pos (by omega) _
  have nr : (0:ℝ)<N := by exact_mod_cast np
  have rp := rpos np
  change (rothNumberNat N:ℝ)≤(1+τ)*A.card at near
  have rA : (0:ℝ)<A.card := by
    by_contra! nonpos
    nlinarith only [near,rp,mul_nonpos_of_nonneg_of_nonpos (show 0≤1+τ by linarith) nonpos]
  apply fail.not_ge
  apply uniform_of_upper A hA hd fit rA hD (by positivity : 0≤3*τ) mesh budget
  intro u v b hv hb
  have normalized : (rothNumberNat b:ℝ)/rothNumberNat N ≤ (b:ℝ)/N+τ := by
    by_contra! big
    apply good
    refine ⟨b,by simpa [N] using hb,Or.inl ?_⟩
    have hh := le_abs_self ((rothNumberNat b:ℝ)/rothNumberNat N-(b:ℝ)/N)
    simpa [N] using (show τ < |(rothNumberNat b:ℝ)/rothNumberNat N-(b:ℝ)/N| by linarith)
  have frac : (b:ℝ)/N≤1 := (div_le_one nr).mpr (by exact_mod_cast hb)
  have nonneg : 0≤(b:ℝ)/N+τ := by positivity
  have error : ((b:ℝ)/N+τ)*(1+τ) ≤ (b:ℝ)/N+3*τ := by
    nlinarith only [mul_le_mul_of_nonneg_right frac tp.le,mul_le_mul_of_nonneg_right t1 tp.le]
  have localcap : ((A∩window u v b).card:ℝ) ≤ rothNumberNat b := by exact_mod_cast cap free u hv b
  calc
    _ ≤ _ := localcap.trans ((div_le_iff₀ rp).mp normalized)
    _ ≤ ((b:ℝ)/N+τ)*((1+τ)*A.card) := mul_le_mul_of_nonneg_left near nonneg
    _ = (((b:ℝ)/N+τ)*(1+τ))*A.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right error rA.le

open Classical in
noncomputable def nearBadWindow (q s m : ℕ) (τ η : ℝ) : Finset ℕ :=
  (range m).filter fun i ↦ NearBadAP q (s+i) τ η

/-- For each target accuracy there is a fixed positive tolerance in extremality
that works throughout all translated intervals and for all affine windows. -/
theorem translated_near_AP_density_zero {q : ℕ} (hq : 2≤q) {η : ℝ} (hη : 0<η) :
    ∃ τ : ℝ, 0<τ ∧ ∀ s : ℕ → ℕ,
    Tendsto (fun m : ℕ ↦ ((nearBadWindow q (s m) m τ η).card:ℝ)/m) atTop (𝓝 0) := by
  classical
  obtain ⟨D,large⟩ := exists_nat_gt (2/η)
  have dr : (0:ℝ)<D := (by positivity : (0:ℝ)<2/η).trans large
  have dp : 0<D := by exact_mod_cast dr
  have mesh : 2≤(D:ℝ)*η := ((div_lt_iff₀ hη).mp large).le
  let τ := min 1 (η/(3*((D:ℝ)+1)))
  have tp : 0<τ := lt_min (by norm_num) (by positivity)
  have t1 : τ≤1 := min_le_left ..
  have budget : ((D:ℝ)+1)*(3*τ)≤η := by
    have bound : τ≤η/(3*((D:ℝ)+1)) := min_le_right ..
    have := (le_div_iff₀ (show (0:ℝ)<3*((D:ℝ)+1) by positivity)).mp bound
    linarith
  refine ⟨τ,tp,?_⟩
  intro s
  have incl (m : ℕ) : nearBadWindow q (s m) m τ η ⊆ RothWindowProfiles.badWindow q (s m) m τ := by
    intro i hi
    obtain ⟨short,bad⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨short,near_implies_profile hq dp tp t1 mesh budget bad⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (RothWindowProfiles.translated_profile_density_zero hq tp t1 s)
  · exact Eventually.of_forall fun _ ↦ by positivity
  · exact Eventually.of_forall fun m ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_card (incl m)) (Nat.cast_nonneg m)

#print axioms near_implies_profile
#print axioms translated_near_AP_density_zero

end RothAPWindows
