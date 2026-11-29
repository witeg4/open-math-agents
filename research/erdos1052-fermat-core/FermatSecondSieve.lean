import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Distinct second-generation divisors can be charged to a single local demand budget. -/
namespace FermatSecondSieve
open Finset

theorem two_step {S : Finset ℕ} {d : ℕ → ℕ} {c l : ℕ}
    (primeS : ∀ r∈S,r.Prime) (primeL : l.Prime)
    (demand : ∀ r, r.Prime → (S.filter (fun p => r∣d p)).card ≤
      c.factorization r + (if r∈S then 1 else 0)) :
    (S.filter (fun p => ∃ r∈S, ¬r∣c ∧ l∣d r ∧ r∣d p)).card ≤ c.factorization l+1 := by
  classical
  let X := S.filter (fun r => ¬r∣c ∧ l∣d r)
  have sub : S.filter (fun p => ∃ r∈S, ¬r∣c ∧ l∣d r ∧ r∣d p) ⊆
      X.biUnion (fun r => S.filter (fun p => r∣d p)) := by
    intro p hp
    obtain ⟨ps,r,rs,off,hit,edge⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨rs,off,hit⟩,mem_filter.mpr ⟨ps,edge⟩⟩
  have count (r : ℕ) (hr : r∈X) : (S.filter (fun p => r∣d p)).card≤1 := by
    obtain ⟨rs,off,_⟩ := mem_filter.mp hr
    simpa [Nat.factorization_eq_zero_of_not_dvd off,rs] using demand r (primeS r rs)
  have subX : X ⊆ S.filter (fun r => l∣d r) := by
    intro r hr
    obtain ⟨rs,_,hit⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨rs,hit⟩
  calc _ ≤ _ := card_le_card sub
       _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _r∈X,1 := sum_le_sum count
       _ = X.card := by simp
       _ ≤ _ := card_le_card subX
       _ ≤ _ := demand l primeL
       _ ≤ _ := by split <;> omega

theorem lift_half {S B : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (half : ∀ q∈S,P q → q+1=2*((q+1)/2)) :
    (S.filter (fun q => P q ∧ (q+1)/2∈B)).card≤B.card := by
  apply card_le_card_of_injOn (fun q => (q+1)/2)
  · intro q h
    exact (mem_filter.mp h).2.2
  · intro q h r g eq
    obtain ⟨qs,hq,_⟩ := mem_filter.mp h
    obtain ⟨rs,hr,_⟩ := mem_filter.mp g
    have qeven:=half q qs hq
    have reven:=half r rs hr
    change (q+1)/2=(r+1)/2 at eq
    omega

theorem all_one_mod_three {D : ℕ} (large : ∀ r∈D.primeFactors,3<r)
    (avoid : ∀ r∈D.primeFactors,¬3∣1+r) : ∀ r∈D.primeFactors,r%3=1 := by
  intro r hr
  have pr:=Nat.prime_of_mem_primeFactors hr
  have pos:=large r hr
  have no : ¬3∣r := fun h => by
    rcases (Nat.dvd_prime pr).mp h with bad|bad <;> omega
  have := avoid r hr
  omega

#print axioms two_step
#print axioms lift_half
#print axioms all_one_mod_three
end FermatSecondSieve
