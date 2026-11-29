import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! Reconstruct an odd exponent from its part supported on primes 1 modulo 3
and explicit size and multiplicity bounds on the complementary primes. -/
namespace OddFactorBound
open Finset

def onePart (a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors.filter (fun p => p%3=1), p^a.factorization p

theorem reconstruct {a B K : ℕ} (odd : Odd a) (lower : 3≤B)
    (maxprime : ∀ p ∈ a.primeFactors, p%3=2 → p≤B)
    (multiplicity : padicValNat 3 a +
      (∑ p ∈ a.primeFactors.filter (fun p => p%3=2), a.factorization p) ≤ K) :
    a ≤ onePart a * B^K := by
  classical
  let P:=a.primeFactors
  let T:=P.filter (fun p => p%3=2)
  let S:=P.filter (fun p => ¬p%3=1)
  have alternatives {p : ℕ} (h : p∈S) : p=3 ∨ p%3=2 := by
    obtain ⟨inside,res⟩:=mem_filter.mp h
    have pr:=Nat.prime_of_mem_primeFactors inside
    by_cases z : p%3=0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_iff_mod_eq_zero.mpr z)).symm
    · exact Or.inr (by omega)
  have cover : S⊆insert 3 T := by
    intro p h
    rcases alternatives h with e|r
    · simp [e]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp h).1,r⟩)
  have bounded {p : ℕ} (h : p∈S) : p≤B := by
    rcases alternatives h with e|r
    · simpa [e] using lower
    · exact maxprime p (mem_filter.mp h).1 r
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p => a.factorization p)
      cover (fun _ _ _ => Nat.zero_le _)
  have outside : 3∉T := by simp [T]
  rw [Finset.sum_insert outside,Nat.factorization_def _ Nat.prime_three] at sub
  have total : (∑ p ∈ S,a.factorization p) ≤ K := sub.trans multiplicity
  have factor : a=onePart a*(∏ p ∈ S,p^a.factorization p) := by
    calc
      a = ∏ p ∈ P,p^a.factorization p := (Nat.prod_factorization_pow_eq_self odd.pos.ne').symm
      _ = _ := (Finset.prod_filter_mul_prod_filter_not P (fun p => p%3=1) (fun p => p^a.factorization p)).symm
  calc
    a = _ := factor
    _ ≤ onePart a*(∏ p ∈ S,B^a.factorization p) := by
      apply Nat.mul_le_mul_left
      exact Finset.prod_le_prod' fun p h => Nat.pow_le_pow_left (bounded h) _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ onePart a*B^K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) total)
#print axioms reconstruct
end OddFactorBound
