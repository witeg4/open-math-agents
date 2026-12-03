import Mathlib

namespace SunOffsets
open Finset

/-- Transfer an admissible offset with a small Goldbach split to the exact
witness conditions on the desk. -/
theorem offset_witness {n d r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hr2 : 2<r)
    (hrs : r<s) (heq : r+s=d+1) (small : (d+1)^2 < 4*n)
    (hp : (n-d).Prime) (hq : (2*d+1).Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 2<a ∧ a<b ∧ a*b<n ∧
      (n-(a+b-1)).Prime ∧ (2*(a+b-1)+1).Prime := by
  refine ⟨r,s,hr,hs,hr2,hrs,?_⟩
  have off : r+s-1=d := by omega
  rw [off]
  refine ⟨?_,hp,hq⟩
  rw [← heq] at small
  zify at small ⊢
  nlinarith [sq_nonneg ((r:ℤ)-s)]

/-- A finite second-moment bound for the number of inputs with many witnesses. -/
theorem many_witnesses {ι : Type*} (I : Finset ι) (R : ι → ℕ) (t M : ℕ)
    (mass : I.card*t + M ≤ ∑ i ∈ I, R i) :
    M^2 ≤ (I.filter (fun i => t ≤ R i)).card * ∑ i ∈ I, (R i)^2 := by
  classical
  let H := I.filter (fun i => t ≤ R i)
  let L := I.filter (fun i => ¬ t ≤ R i)
  have low : (∑ i ∈ L, R i) ≤ I.card*t := calc
    _ ≤ ∑ _i ∈ L, t := Finset.sum_le_sum (fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      omega)
    _ = L.card * t := by simp
    _ ≤ I.card * t := Nat.mul_le_mul_right _ (Finset.card_filter_le ..)
  have split : (∑ i ∈ H, R i) + (∑ i ∈ L, R i) = ∑ i ∈ I, R i :=
    Finset.sum_filter_add_sum_filter_not I _ R
  have high : M ≤ ∑ i ∈ H, R i := by omega
  calc
    M^2 ≤ (∑ i ∈ H, R i)^2 := Nat.pow_le_pow_left high _
    _ ≤ H.card * ∑ i ∈ H, (R i)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ H.card * ∑ i ∈ I, (R i)^2 := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset
      (Finset.filter_subset _ _))

end SunOffsets
