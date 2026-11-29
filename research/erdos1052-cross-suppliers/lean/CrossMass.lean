import Fixed243Fractions

namespace TwoCoreAbundance
open Finset Fixed243Mass Fixed243Potential Fixed243Fractions

theorem cap_double {q : ℕ} (hq : 2≤q) : cap (2*q-1)=value q := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+2 := ⟨q-2,by omega⟩
  unfold cap value
  rw [show 2*(i+2)-1-1=2*(i+1) by omega,show i+2-1=i+1 by omega]
  push_cast
  field_simp
  <;> ring

theorem weight_eq {L q : ℕ} (cut : 2≤L) (hq : 2≤q) :
    Fixed243Potential.w L q=cap (max L (2*q-1)) := by
  rw [Fixed243Potential.w,←cap_double hq]
  rcases le_total L (2*q-1) with h|h
  · rw [max_eq_right h,min_eq_left (cap_mono cut h)]
  · rw [max_eq_left h,min_eq_right (cap_mono (by omega) h)]

theorem prime_tags {L : ℕ} (cut : 2≤L) (tags : List ℕ) (pr : ∀ q∈tags,q.Prime) :
    weight (Fixed243Potential.w L) tags.prod =
      (tags.map (fun q => cap (max L (2*q-1)))).prod := by
  induction tags with
  | nil => simp [weight]
  | cons q qs ih =>
    have hq:=pr q (by simp)
    have rest (p) (hp : p∈qs) := pr p (List.mem_cons_of_mem _ hp)
    have nz := List.prod_ne_zero (fun h => (rest 0 h).ne_zero rfl)
    simpa only [List.prod_cons,List.map_cons,weight_mul _ hq.ne_zero nz,
      weight_prime _ hq,weight_eq cut hq.two_le,ih rest]

theorem remaining {L : ℕ} (cut : 2≤L) (tags : List ℕ) (S : Finset ℕ) (d : ℕ→ℕ)
    (pt : ∀ q∈tags,q.Prime) (ps : ∀ p∈S,p.Prime)
    (above : ∀ p∈S,L≤p) (dp : ∀ p∈S,d p≠0) (ds : ∀ p∈S,2*d p≤p+1)
    (ledger : (∏ p∈S,d p) ∣ tags.prod*(∏ p∈S,p)) :
    (∏ p∈S,ratio p) ≤ (tags.map (fun q => cap (max L (2*q-1)))).prod *
      (∏ p∈S,if d p=1 then cap p else 1) := by
  have inequality := residual (W:=tags.prod) (S:=S) (d:=d) (A:=ratio)
    (w:=Fixed243Potential.w L) (E:=fun p => if d p=1 then cap p else 1) (one_w L)
    (List.prod_ne_zero (fun h => (pt 0 h).ne_zero rfl)) ps dp ledger
    (fun p hp => local_bound cut (above p hp) (dp p hp) (ds p hp))
  rwa [prime_tags cut tags pt] at inequality

section
variable {ι : Type*} [DecidableEq ι]

theorem omitted_lower (S : Finset ι) (u : ι→ℚ) (pos : ∀ i∈S,0≤u i)
    (one : ∀ i∈S,u i≤1) : 1-(∑ i∈S,u i) ≤ ∏ i∈S,(1-u i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have pa:=pos a (mem_insert_self ..)
    have oa:=one a (mem_insert_self ..)
    have step:=ih (fun i hi => pos i (mem_insert_of_mem hi)) (fun i hi => one i (mem_insert_of_mem hi))
    have nonneg : 0≤∑ i∈s,u i := sum_nonneg (fun i hi => pos i (mem_insert_of_mem hi))
    rw [sum_insert ha,prod_insert ha]
    have prodPos := mul_nonneg pa nonneg
    exact (show 1-(u a+∑ i∈s,u i) ≤ (1-u a)*(1-∑ i∈s,u i) by nlinarith).trans
      (mul_le_mul_of_nonneg_left step (by linarith))

theorem omitted_upper (S : Finset ι) (u : ι→ℚ) (D : ℚ) (pos : ∀ i∈S,0≤u i)
    (one : ∀ i∈S,u i≤1) (sum : (∑ i∈S,u i)≤D) (bound : D<1) :
    (∏ i∈S,(1-u i)⁻¹) ≤ (1-D)⁻¹ := by
  rw [prod_inv_distrib]
  apply inv_anti₀ (by linarith)
  exact (sub_le_sub_left sum 1).trans (omitted_lower S u pos one)
end

#print axioms remaining
#print axioms omitted_upper
end TwoCoreAbundance
