import Mathlib

open Filter Finset
open scoped Topology

namespace ArtinFiniteSieve

noncomputable def weighted (A : ℕ → Prop) (N : ℕ) : ℝ :=
  (@Nat.count A (Classical.decPred A) N : ℝ) * Real.log (N : ℝ) / N

def Density (A : ℕ → Prop) (c : ℝ) : Prop :=
  Tendsto (weighted A) atTop (𝓝 c)

private theorem eqPred {A B : ℕ → Prop} (h : ∀ p, A p ↔ B p) : A = B :=
  funext fun p => propext (h p)

/-- Removing one class is subtraction of the two normalized counting functions. -/
theorem remove_class {A B : ℕ → Prop} {a b : ℝ}
    (hA : Density A a) (hAB : Density (fun p => A p ∧ B p) b) :
    Density (fun p => A p ∧ ¬ B p) (a-b) := by
  classical
  have count (N : ℕ) :
      @Nat.count (fun p => A p ∧ ¬B p) (Classical.decPred _) N +
      @Nat.count (fun p => A p ∧ B p) (Classical.decPred _) N = @Nat.count A (Classical.decPred _) N := by
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [Nat.count_succ]
      by_cases ha : A N <;> by_cases hb : B N <;> simp [ha,hb] <;> omega
  apply (hA.sub hAB).congr'
  filter_upwards with N
  simp only [weighted]
  have hc := congrArg (fun m : ℕ => (m:ℝ)) (count N)
  push_cast at hc
  change _ - _ = _
  rw [← hc]
  ring

/-- Finite inclusion-exclusion, retaining arbitrary base classes and local factors. -/
theorem sieve (S : Finset ℕ) (A : ℕ → Prop) (bad : ℕ → ℕ → Prop) (w : ℕ → ℝ) (c : ℝ)
    (joint : ∀ T ⊆ S, Density (fun p => A p ∧ ∀ q ∈ T, bad q p) (c * ∏ q ∈ T, w q)) :
    Density (fun p => A p ∧ ∀ q ∈ S, ¬bad q p) (c * ∏ q ∈ S, (1-w q)) := by
  classical
  induction S using Finset.induction_on generalizing A c with
  | empty => simpa using joint ∅ (by simp)
  | @insert q S hq ih =>
    have h₀ := ih A c (fun T hT => joint T (hT.trans (Finset.subset_insert ..)))
    have h₁ := ih (fun p => A p ∧ bad q p) (c*w q) (by
      intro T hT
      have h := joint (insert q T) (Finset.insert_subset_insert q hT)
      rw [Finset.prod_insert (fun h => hq (hT h))] at h
      simpa [and_assoc, mul_assoc] using h)
    have h₁' : Density (fun p => (A p ∧ ∀ t ∈ S, ¬bad t p) ∧ bad q p)
        ((c*w q) * ∏ t ∈ S, (1-w t)) := by
      convert h₁ using 1
      apply eqPred
      intro p
      tauto
    have h := remove_class h₀ h₁'
    rw [Finset.prod_insert hq]
    convert h using 1
    · apply eqPred
      intro p
      simp only [Finset.forall_mem_insert]
      tauto
    · ring

noncomputable def idx (p : ℕ) : ℕ := (p-1) / orderOf (2 : ZMod p)

noncomputable def weight (q : ℕ) : ℝ := 1 / ((q:ℝ)*((q:ℝ)-1))

def OddPrimes (T : Finset ℕ) : Prop := ∀ q ∈ T, q.Prime ∧ 2<q

theorem single_index {p q : ℕ} (hp : p.Prime) (p2 : 2<p) :
    q ∣ idx p ↔ q ∣ p-1 ∧ (2 : ZMod p)^((p-1)/q) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact (not_le_of_gt p2) (Nat.le_of_dvd (by decide) hd)
  have ho : orderOf (2 : ZMod p) ∣ p-1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ne)
  rw [idx, Nat.dvd_div_iff_mul_dvd ho, ← orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro hm
    have hq : q ∣ p-1 := (dvd_mul_left q _).trans hm
    exact ⟨hq, (Nat.dvd_div_iff_mul_dvd hq).2 (by simpa [mul_comm] using hm)⟩
  · rintro ⟨hq,h⟩
    simpa [mul_comm] using (Nat.dvd_div_iff_mul_dvd hq).1 h

theorem squarefree_product (T : Finset ℕ) (ht : OddPrimes T) (d : ℕ) :
    (∏ q ∈ T, q) ∣ d ↔ ∀ q ∈ T, q ∣ d := by
  refine ⟨fun h q hq => (Finset.dvd_prod_of_mem id hq).trans h, fun h => ?_⟩
  apply Finset.prod_dvd_of_isRelPrime _ h
  intro i hi j hj ne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (ht _ hi).1 (ht _ hj).1).mpr ne)

end ArtinFiniteSieve
