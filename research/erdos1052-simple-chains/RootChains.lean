import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib

namespace RootChains
open Finset
open OMA.R_Erdos1052_erdos_1052_R2

/-- Every simple supplier has a finite ascending chain to a simple prime funded by a nonsimple shift. -/
theorem terminal {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let G := fun x y : ℕ => x∈S ∧ y∈S ∧ 2*x≤y+1 ∧ x∣y+1
    ∀ p∈S, ∃ t∈S, Relation.ReflTransGen G p t ∧ (∀ u∈S, ¬ t∣u+1) ∧
      ∃ b∈n.primeFactors, b∉S ∧ t∣1+b^n.factorization b := by
  classical
  intro S G
  have product : (∏ b∈n.primeFactors, (1+b^n.factorization b))=2*n :=
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have increase {p u : ℕ} (hp : p∈S) (hu : u∈S) (d : p∣u+1) : 2*p≤u+1 := by
    have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have up := Nat.prime_of_mem_primeFactors (mem_filter.mp hu).1
    have odd := up.eq_two_or_odd.resolve_left (mem_filter.mp hu).2.1
    have co : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (fun div =>
      (mem_filter.mp hp).2.1 (((Nat.dvd_prime pp).mp div).resolve_left (by decide)).symm)
    exact Nat.le_of_dvd (by omega) (co.mul_dvd_of_dvd_of_dvd (by omega) d)
  have climb (k : ℕ) : ∀ p∈S, n-p=k → ∃ t∈S, Relation.ReflTransGen G p t ∧
      (∀ u∈S, ¬ t∣u+1) ∧ ∃ b∈n.primeFactors, b∉S ∧ t∣1+b^n.factorization b := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hp hk
      by_cases atop : ∀ u∈S, ¬ p∣u+1
      · have pf := (mem_filter.mp hp).1
        have pp := Nat.prime_of_mem_primeFactors pf
        have pd : p ∣ ∏ b∈n.primeFactors,(1+b^n.factorization b) := by
          rw [product]
          exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors pf) 2
        obtain ⟨b,hb,d⟩ := (pp.prime.dvd_finsetProd_iff (fun b : ℕ => 1+b^n.factorization b)).mp pd
        have outside : b∉S := by
          intro bs
          have e := (mem_filter.mp bs).2.2
          exact atop b bs (by simpa [e,Nat.add_comm] using d)
        exact ⟨p,hp,.refl,atop,b,hb,outside,d⟩
      · push Not at atop
        obtain ⟨u,hu,d⟩ := atop
        have grow := increase hp hu d
        have pp := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
        have ub := Nat.le_of_mem_primeFactors (mem_filter.mp hu).1
        obtain ⟨t,ht,path,rt,source⟩ := ih (n-u) (by omega) u hu rfl
        exact ⟨t,ht,Relation.ReflTransGen.head (show G p u from ⟨hp,hu,grow,d⟩) path,rt,source⟩
  exact fun p hp => climb (n-p) p hp rfl

#print axioms terminal
end RootChains
