import Fixed243Search
import Mathlib.FieldTheory.Finite.Basic

/-! Every prime survives the numerical certificate's necessary primality test. -/
namespace Fixed243PrimeTest
open Fixed243Search

theorem modular (p n a : ℕ) : modAux p n a = a^n%p := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    cases n with
    | zero => simp [modAux]
    | succ n =>
      rw [modAux]
      rw [ih ((n+1)/2) (by omega)]
      have block : ((a*a%p)^((n+1)/2))%p = (a^(2*((n+1)/2)))%p := by
        rw [←Nat.pow_mod,←pow_two,←pow_mul]
      rw [block]
      split
      next odd =>
        conv_rhs => rw [show n+1 = 2*((n+1)/2)+1 by omega,pow_succ]
        rw [Nat.mul_mod a,Nat.mod_mod,←Nat.mul_mod,Nat.mul_comm a]
      next even =>
        conv_rhs => rw [show n+1=2*((n+1)/2) by omega]

theorem probable {p : ℕ} (pr : p.Prime) : possible p=true := by
  have tests : trial.all (fun q => decide (p=q ∨ p%q≠0))=true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    by_cases z : p%q=0
    · have nontriv : ∀ r∈trial, 1<r := by decide +kernel
      rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero z) with one|eq
      · have := nontriv _ hq; omega
      · exact Or.inl eq.symm
    · exact Or.inr z
  simp only [possible,decide_eq_true pr.two_le,tests,Bool.true_and,Bool.or_eq_true]
  by_cases two : p=2
  · subst p; decide
  · right
    apply decide_eq_true
    rw [modular]
    have co : (2:ℕ).Coprime p := (Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun dv => two ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp dv).symm)
    have h := Nat.ModEq.pow_card_sub_one_eq_one pr co
    change 2^(p-1)%p=1%p at h
    simpa [Nat.mod_eq_of_lt pr.one_lt] using h

#print axioms probable
end Fixed243PrimeTest
