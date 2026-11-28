import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Comparison with OAI.Combinatorics.Progressions.Model at adc7f124.
The two positive-step lemmas are from the merged event reductions R2 and R2.H1.R1.
-/
namespace ProgressionComparison
open Finset

def HasAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

noncomputable def externalMax (k N : ℕ) : ℕ := by
  classical
  exact (((Icc 1 N).powerset).filter fun S : Finset ℕ ↦ ¬ HasAP (S : Set ℕ) k).sup card

noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

lemma free_of_noAP {V : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ V) :
    (V : Set ℕ).IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  intro T hsub hT
  obtain ⟨a, d, hcard, hterms⟩ := hT
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    rw [hs] at hcard
    exact hk'.ne (by simpa using hcard)
  exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim


theorem same_max {k : ℕ} (hk : 1 < k) (N : ℕ) : r k N = externalMax k N := by
  classical
  let F := ((Icc 1 N).powerset).filter fun S : Finset ℕ ↦ ¬ HasAP (S : Set ℕ) k
  change sSup _ = F.sup card
  have memF (S : Finset ℕ) : S ∈ F ↔ S ⊆ Icc 1 N ∧ ¬ HasAP (S : Set ℕ) k := by
    simp [F]
  have hb : BddAbove {card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
    refine ⟨N,?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (card_le_card hs).trans_eq (Nat.card_Icc _ _)
  apply le_antisymm
  · apply csSup_le'
    rintro _ ⟨S, hs, hf, rfl⟩
    exact Finset.le_sup (f := card) ((memF S).mpr ⟨hs, no_positive_step hk hf⟩)
  · apply Finset.sup_le
    intro S hS
    obtain ⟨hs,hf⟩ := (memF S).mp hS
    exact le_csSup hb ⟨S,hs,free_of_noAP hk hf,rfl⟩

theorem length_zero (N : ℕ) : externalMax 0 N = 0 := by
  classical
  have allAP (S : Finset ℕ) : HasAP (S : Set ℕ) 0 := ⟨0,1,by decide,by simp⟩
  simp [externalMax,allAP]

theorem length_one (N : ℕ) : externalMax 1 N = 0 := by
  classical
  unfold externalMax
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro S hs
  obtain ⟨_,hn⟩ := mem_filter.mp hs
  by_contra! h
  obtain ⟨a, ha⟩ := card_pos.mp h
  apply hn
  refine ⟨a,1,by decide,?_⟩
  intro i hi
  have : i=0 := by omega
  simpa [this] using ha

theorem dyadic_subsequence {k : ℕ} (hk : 1 < k) {b t : ℕ} (ht : 0<t)
    (h : Summable (fun j : ℕ ↦ (externalMax k (b^j) : ℝ) / (b : ℝ)^j)) :
    Summable (fun j : ℕ ↦ (r k ((b^t)^j) : ℝ) / ((b : ℝ)^t)^j) := by
  have inj : Function.Injective (fun j : ℕ ↦ t*j) := by
    intro a c h
    exact Nat.eq_of_mul_eq_mul_left ht h
  simpa only [Function.comp_def, ← pow_mul, same_max hk] using h.comp_injective inj
end ProgressionComparison
#print axioms ProgressionComparison.same_max
#print axioms ProgressionComparison.dyadic_subsequence
