import Loads
import Mathlib.NumberTheory.Multiplicity

namespace MultiSupplier
open Finset

theorem three_row {p e : ℕ} (res : p%3=2) (odd : Odd e) :
    (1+p^e).factorization 3=(p+1).factorization 3+e.factorization 3 := by
  have div : 3∣p+1 := by omega
  have cop : ¬3∣p := by omega
  simpa only [Nat.factorization_def _ Nat.prime_three,one_pow,Nat.add_comm 1 (p^e)] using
    (padicValNat.pow_add_pow (p:=3) (x:=p) (y:=1) (by decide) div cop odd)

theorem three_sources {p e : ℕ} (dv : 3∣1+p^e) : p%3=2 ∧ Odd e := by
  have zero : (1+p^e)%3=0 := Nat.mod_eq_zero_of_dvd dv
  have sq : ∀ t : ℕ, (t*t)%3≠2 := by
    intro t
    rw [Nat.mul_mod]
    have h : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
    rcases h with h|h|h <;> rw [h] <;> decide
  have odd : Odd e := by
    rcases Nat.even_or_odd e with ⟨k,hk⟩|h
    · rw [hk,pow_add] at zero
      have := sq (p^k)
      omega
    · exact h
  have res : p%3=2 := by
    by_contra! other
    have h : p%3=0 ∨ p%3=1 := by omega
    have red := (Nat.mod_modEq p 3).symm.pow e
    rcases h with h|h
    · rw [h,zero_pow (Odd.pos odd).ne'] at red
      change p^e%3=0%3 at red
      omega
    · rw [h,one_pow] at red
      change p^e%3=1%3 at red
      omega
  exact ⟨res,odd⟩

theorem exact_three_budget {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 3=
      ∑ p∈n.primeFactors.filter (fun p => p%3=2 ∧ Odd (n.factorization p)),
        ((p+1).factorization 3+(n.factorization p).factorization 3) := by
  classical
  rw [←total unit (by decide : 3≠2)]
  have eqn : sources n 3=n.primeFactors.filter (fun p => p%3=2 ∧ Odd (n.factorization p)) := by
    apply Finset.ext
    intro p
    unfold sources
    rw [mem_filter,mem_filter]
    unfold comp
    constructor
    · rintro ⟨m,d⟩
      exact ⟨m,three_sources d⟩
    · rintro ⟨m,res,odd⟩
      have d : 3∣p+1 := by omega
      refine ⟨m,?_⟩
      simpa only [one_pow,Nat.add_comm 1 (p^n.factorization p)] using (d.trans (odd.nat_add_dvd_pow_add_pow p 1))
  rw [eqn]
  apply sum_congr rfl
  intro p pm
  exact three_row (mem_filter.mp pm).2.1 (mem_filter.mp pm).2.2
#print axioms exact_three_budget
end MultiSupplier
