import Mathlib

namespace EightEnvelope
open Finset

theorem at_most_three {S : Finset ℕ} {p s : ℕ}
    (w : 65537 ∈ S) (a : p ∈ S) (b : s ∈ S) (np : p ≠ s)
    (hp : 94465 < p) (hs : 94465 < s)
    (mass : (5001/5000 : ℚ) < ∏ z∈S,(1+5/(z:ℚ))) : 4 ≤ S.card := by
  classical
  by_contra! small
  have wp : (65537:ℕ) ≠ p := by omega
  have ws : (65537:ℕ) ≠ s := by omega
  have sub : ({65537,p,s}:Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact w
    · exact a
    · exact b
  have pc : ({65537,p,s}:Finset ℕ).card = 3 := by simp [wp,ws,np]
  have same : ({65537,p,s}:Finset ℕ) = S :=
    eq_of_subset_of_card_le sub (by omega)
  rw [←same,prod_insert (by simp [wp,ws]),prod_pair np] at mass
  have up {x : ℕ} (hx : 94465 < x) : 1+5/(x:ℚ) ≤ 1+5/(94465:ℚ) := by
    have hx' : (94465:ℚ) ≤ x := by exact_mod_cast hx.le
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤5) (by norm_num) hx']
  have lo : 0 ≤ 1+5/(s:ℚ) := by positivity
  have upper := mul_le_mul (up hp) (up hs) lo (by norm_num)
  have final := mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℚ) ≤ 1+5/65537)
  norm_num at final mass
  linarith

theorem third {S : Finset ℕ} {p : ℕ} (w : 65537 ∈ S) (a : p ∈ S)
    (big : 65537 < p) (card : S.card = 3) :
    ∃ s : ℕ, s ≠ 65537 ∧ s ≠ p ∧ S={65537,p,s} := by
  classical
  let R := (S.erase 65537).erase p
  have pe : p ∈ S.erase 65537 := mem_erase.mpr ⟨ne_of_gt big,a⟩
  have cR : R.card=1 := by
    simp [R,card_erase_of_mem pe,card_erase_of_mem w,card]
  obtain ⟨s,rs⟩ := card_eq_one.mp cR
  have sm : s∈R := by simp [rs]
  obtain ⟨sp,sw,sm'⟩ := (show s ≠ p ∧ s ≠ 65537 ∧ s ∈ S by simpa [R] using sm)
  refine ⟨s,sw,sp,?_⟩
  have sub : ({65537,p,s}:Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact w
    · exact a
    · exact sm'
  have c : ({65537,p,s}:Finset ℕ).card=3 := by simp [ne_of_lt big,Ne.symm sw,Ne.symm sp]
  exact (eq_of_subset_of_card_le sub (by omega)).symm

end EightEnvelope
