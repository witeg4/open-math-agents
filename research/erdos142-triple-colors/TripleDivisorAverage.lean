import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

namespace TripleDivisorAverage
open Finset

/-- Count the same incidences once by modulus and once by progression. -/
theorem incidence {ι : Type*} (F : Finset ℕ) (T : Finset ι) (step : ι → ℕ) {R : ℕ}
    (limited : ∀ x∈T,(F.filter (fun m => m∣step x)).card ≤ R) :
    ∑ m∈F,(T.filter (fun x => m∣step x)).card ≤ R*T.card := by
  classical
  calc _ = ∑ x∈T,(F.filter (fun m => m∣step x)).card :=
             sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun m x => m∣step x)
       _ ≤ ∑ _x∈T,R := sum_le_sum limited
       _ = _ := by simp [Nat.mul_comm]

theorem choose_modulus {ι : Type*} {F : Finset ℕ} {T : Finset ι} (step : ι → ℕ)
    {R u v K N k : ℕ} (nonempty : F.Nonempty)
    (limited : ∀ x∈T,(F.filter (fun m => m∣step x)).card≤R)
    (budget : v^2*(F.card*k+R*T.card)≤K*N*u^2*F.card) :
    ∃ m∈F,v^2*(k+(T.filter (fun x => m∣step x)).card)≤K*N*u^2 := by
  classical
  have total := incidence F T step limited
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty nonempty bad
  simp only [sum_const,nsmul_eq_mul] at strict
  rw [←mul_sum,sum_add_distrib] at strict
  simp only [sum_const, nsmul_eq_mul] at strict
  have upper := (Nat.mul_le_mul_left (v^2) (Nat.add_le_add_left total (F.card*k))).trans budget
  rw [Nat.mul_comm (K*N*u^2) F.card] at upper
  apply Nat.not_lt_of_ge upper
  simpa using strict

theorem disjoint_large_moduli {F : Finset ℕ} {N t : ℕ} (positive : 0<t) (bound : t≤N)
    (pairs : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Nat.Coprime i j ∧ N < i * j) :
    (F.filter (fun m => m∣t)).card≤1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨fi,di⟩ := mem_filter.mp hi
  obtain ⟨fj,dj⟩ := mem_filter.mp hj
  by_contra neq
  obtain ⟨cop,large⟩ := pairs i fi j fj neq
  have product := Nat.le_of_dvd positive (cop.mul_dvd_of_dvd_of_dvd di dj)
  omega

#print axioms incidence
#print axioms choose_modulus
#print axioms disjoint_large_moduli
end TripleDivisorAverage
