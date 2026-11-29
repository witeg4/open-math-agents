import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib

namespace RootSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R2

/-- The single copy of each simple prime has one donor and cannot be lifted within its shift. -/
theorem unique_source {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors.filter (fun x => x≠2 ∧ n.factorization x=1)) :
    ∃ b∈n.primeFactors, p∣1+b^n.factorization b ∧ ¬p^2∣1+b^n.factorization b ∧
      ∀ c∈n.primeFactors, p∣1+c^n.factorization c → c=b := by
  classical
  obtain ⟨pf,p2,pe⟩ := mem_filter.mp hp
  have pr := Nat.prime_of_mem_primeFactors pf
  let w := fun b : ℕ => 1+b^n.factorization b
  let J := n.primeFactors.filter (fun b => p∣w b)
  have nz (b) : w b≠0 := by dsimp [w]; positivity
  have total : (∏ b∈n.primeFactors,w b)=2*n :=
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have value := congrArg (fun v : ℕ => v.factorization p) total
  change (∏ b∈n.primeFactors,w b).factorization p=(2*n).factorization p at value
  rw [Nat.factorization_prod_apply (fun b _ => nz b),Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.prime_two.factorization,Finsupp.single_apply,
    if_neg (Ne.symm p2),zero_add,pe] at value
  have one : (∑ b∈J,(w b).factorization p)=1 := by
    rw [←value]
    apply sum_subset (filter_subset ..)
    intro b hb absent
    exact Nat.factorization_eq_zero_of_not_dvd (fun d => absent (mem_filter.mpr ⟨hb,d⟩))
  have low : J.card ≤ ∑ b∈J,(w b).factorization p := by
    calc J.card = ∑ _b∈J,1 := by simp
         _ ≤ _ := sum_le_sum (fun b hb => (pr.dvd_iff_one_le_factorization (nz b)).mp (mem_filter.mp hb).2)
  have non : J.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at one
    simp at one
  have size : J.card=1 := by have := card_pos.mpr non; omega
  obtain ⟨b,eqb⟩ := card_eq_one.mp size
  have bj : b∈J := by simp [eqb]
  obtain ⟨bf,bd⟩ := mem_filter.mp bj
  have val : (w b).factorization p=1 := by simpa only [eqb,sum_singleton] using one
  refine ⟨b,bf,bd,?_,?_⟩
  · intro sq
    have e := (pr.pow_dvd_iff_le_factorization (nz b)).mp sq
    omega
  · intro c cf cd
    exact mem_singleton.mp (eqb ▸ (show c∈J from mem_filter.mpr ⟨cf,cd⟩))

#print axioms unique_source
end RootSource
