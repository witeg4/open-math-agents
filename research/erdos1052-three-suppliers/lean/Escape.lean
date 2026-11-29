import Loads
import Mathlib

namespace MultiSupplier
open Finset

/-- A cubic receiver with two distinct simple donors leaves one unit of valuation
for all components in a set of repeated donors taken together. -/
theorem reserved {n s : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) (pr : s.Prime)
    (odd : s≠2) (cube : n.factorization s=3) {p b : ℕ} (pb : p≠b)
    (pd : p∈sources n s) (bd : b∈sources n s) (T : Finset ℕ) (sub : T⊆n.primeFactors)
    (np : p∉T) (nb : b∉T) :
    ∑ q∈T,(comp n q).factorization s≤1 := by
  classical
  let F := fun q => (comp n q).factorization s
  let A := T.filter (fun q => s∣comp n q)
  have same : ∑ q∈A,F q=∑ q∈T,F q := by
    apply sum_subset (filter_subset ..)
    intro x xm out
    exact Nat.factorization_eq_zero_of_not_dvd (fun d => out (mem_filter.mpr ⟨xm,d⟩))
  have sub' : insert p (insert b A) ⊆ sources n s := by
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl|rfl|h
    · exact pd
    · exact bd
    · exact mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have bA : b∉A := fun hb => nb (mem_filter.mp hb).1
  have pA : p∉insert b A := by
    simp only [mem_insert,not_or]
    exact ⟨pb,fun hp => np (mem_filter.mp hp).1⟩
  have le := sum_le_sum_of_subset_of_nonneg (f:=F) sub' (fun _ _ _ => Nat.zero_le _)
  have total' : ∑ q∈sources n s,F q=3 := (total unit odd).trans cube
  rw [sum_insert pA,sum_insert bA,same,total'] at le
  have pge : 1≤F p := pos pr pd
  have bge : 1≤F b := pos pr bd
  change ∑ q∈T,F q≤1
  omega

/-- A finite collection of receivers with unit capacity cannot absorb every
non-3 factor of the indicated outputs if each output exceeds three times its input. -/
theorem escape_product (T : Finset ℕ) (nonempty : T.Nonempty) (prime : ∀ q∈T,Nat.Prime q)
    (A : ℕ → ℕ) (growth : ∀ q∈T,3*q<A q) (sq : ∀ q∈T,¬9∣A q)
    (cap : ∀ s∈T,∑ q∈T,(A q).factorization s≤1) :
    ∃ q∈T,∃ s : ℕ, s.Prime ∧ s≠3 ∧ s∉T ∧ s∣A q := by
  classical
  by_contra denied
  let P := ∏ q∈T,A q
  let D := ∏ q∈T,3*q
  have apos : ∀ q∈T,0<A q := fun q m => lt_of_le_of_lt (Nat.zero_le _) (growth q m)
  have dpos : ∀ q∈T,0<3*q := fun q m => Nat.mul_pos (by decide) (prime q m).pos
  have ppos : 0<P := prod_pos apos
  have dpositive : 0<D := prod_pos dpos
  have greater : D<P := prod_lt_prod_of_nonempty dpos growth nonempty
  have div : P∣D := by
    apply (Nat.factorization_le_iff_dvd ppos.ne' dpositive.ne').mp
    intro s
    change (∏ q∈T,A q).factorization s ≤ D.factorization s
    rw [Nat.factorization_prod_apply (fun q m => (apos q m).ne')]
    by_cases s3 : s=3
    · subst s
      have small : ∑ q∈T,(A q).factorization 3 ≤ ∑ _q∈T,1 := by
        apply sum_le_sum
        intro q qm
        have bound : ¬2≤(A q).factorization 3 := fun h =>
          sq q qm ((Nat.prime_three.pow_dvd_iff_le_factorization (apos q qm).ne').mpr h)
        omega
      refine small.trans ?_
      change _ ≤ (∏ q∈T,3*q).factorization 3
      rw [Nat.factorization_prod_apply (fun q m => (dpos q m).ne')]
      apply sum_le_sum
      intro q qm
      exact Nat.prime_three.factorization_pos_of_dvd (dpos q qm).ne' (dvd_mul_right 3 q)
    · by_cases inT : s∈T
      · refine (cap s inT).trans ((prime s inT).factorization_pos_of_dvd dpositive.ne' ?_)
        exact (dvd_mul_left s 3).trans (dvd_prod_of_mem (fun q : ℕ => 3*q) inT)
      · have eqn : ∑ q∈T,(A q).factorization s=0 := by
          apply sum_eq_zero
          intro q qm
          by_cases sp : s.Prime
          · exact Nat.factorization_eq_zero_of_not_dvd (fun dv => denied ⟨q,qm,s,sp,s3,inT,dv⟩)
          · exact Nat.factorization_eq_zero_of_not_prime _ sp
        rw [eqn]
        exact Nat.zero_le _
  exact greater.not_ge (Nat.le_of_dvd dpositive div)
#print axioms escape_product
end MultiSupplier
