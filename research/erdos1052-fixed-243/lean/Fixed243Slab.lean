import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Exact cancellation of an entire dyadic interval from a residual prime balance. -/
namespace Fixed243Slab
open Finset

theorem coprime_large {A L : ℕ} {Q : Finset ℕ} (pos : 0<A) (small : A<L)
    (pr : ∀ p∈Q,p.Prime) (big : ∀ p∈Q,L≤p) : A.Coprime (∏ p∈Q,p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  apply Nat.Coprime.symm
  apply (pr p hp).coprime_iff_not_dvd.mpr
  exact fun h => (not_lt_of_ge (Nat.le_of_dvd pos h)) (small.trans_le (big p hp))

theorem represented {h W L : ℕ} {Q : Finset ℕ} {d : ℕ → ℕ}
    (pos : 0<h) (small : h<L) (pr : ∀ p∈Q,p.Prime) (big : ∀ p∈Q,L≤p)
    (bal : h*(∏ p∈Q,d p)∣W*(∏ p∈Q,p)) : h∣W := by
  exact (coprime_large pos small pr big).dvd_of_dvd_mul_right
    ((dvd_mul_right h _).trans bal)

theorem step {h W L : ℕ} {Q C : Finset ℕ} {d : ℕ → ℕ}
    (sub : C⊆Q) (pr : ∀ p∈Q,p.Prime) (big : ∀ p∈Q,L≤p)
    (pos : ∀ p∈C,0<d p) (small : ∀ p∈C,d p<L)
    (bal : h*(∏ p∈Q,d p)∣W*(∏ p∈Q,p)) :
    (∏ p∈C,d p)∣W ∧ h*(∏ p∈Q \ C,d p) ∣
      ((W/(∏ p∈C,d p))*(∏ p∈C,p))*(∏ p∈Q \ C,p) := by
  have l := prod_sdiff sub (f:=d)
  have r := prod_sdiff sub (f:=fun p : ℕ => p)
  have disc : (∏ p∈C,d p).Coprime (∏ p∈Q,p) :=
    Nat.coprime_prod_left_iff.mpr (fun p hp => coprime_large (pos p hp) (small p hp) pr big)
  have dsub : (∏ p∈C,d p)∣∏ p∈Q,d p := prod_dvd_prod_of_subset _ _ d sub
  have covered := disc.dvd_of_dvd_mul_right ((dsub.trans (dvd_mul_left _ h)).trans bal)
  refine ⟨covered,?_⟩
  have cp : 0<∏ p∈C,d p := prod_pos pos
  obtain ⟨v,hv⟩ := covered
  have quo : W/(∏ p∈C,d p)=v := by rw [hv,Nat.mul_div_cancel_left _ cp]
  rw [quo]
  apply (Nat.mul_dvd_mul_iff_left cp).mp
  rw [←l,←r,hv] at bal
  convert bal using 1 <;> ring

#print axioms represented
#print axioms step
end Fixed243Slab
