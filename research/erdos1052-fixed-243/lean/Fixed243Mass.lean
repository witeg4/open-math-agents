import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

/-! Multiplicative weights for exact abundance bounds under odd-shift divisibility. -/
namespace Fixed243Mass
open Finset

def weight (w : ℕ → ℚ≥0) (n : ℕ) := (n.primeFactorsList.map w).prod

theorem weight_mul (w : ℕ → ℚ≥0) {a b : ℕ} (ha : a≠0) (hb : b≠0) :
    weight w (a*b) = weight w a * weight w b := by
  have perm := ((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq
  simpa [weight,List.map_append] using perm

theorem weight_prime (w : ℕ → ℚ≥0) {p : ℕ} (hp : p.Prime) : weight w p = w p := by
  simp [weight,Nat.primeFactorsList_prime hp]

theorem weight_one_le {w : ℕ → ℚ≥0} (one : ∀ p,1≤w p) (n : ℕ) : 1≤weight w n := by
  apply List.one_le_prod
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact one p

theorem weight_dvd {w : ℕ → ℚ≥0} (one : ∀ p,1≤w p) {a b : ℕ} (hb : b≠0)
    (div : a∣b) : weight w a ≤ weight w b := by
  obtain ⟨k,eq⟩ := div
  have ha : a≠0 := fun h => hb (by simp [eq,h])
  have hk : k≠0 := fun h => hb (by simp [eq,h])
  rw [eq,weight_mul w ha hk]
  exact le_mul_of_one_le_right (by positivity) (weight_one_le one k)

theorem weight_prod {ι : Type*} (w : ℕ → ℚ≥0) (S : Finset ι) (f : ι → ℕ)
    (pos : ∀ x∈S,f x≠0) : weight w (∏ x∈S,f x) = ∏ x∈S,weight w (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weight]
  | @insert a s ha ih =>
    have pf : ∀ x∈s,f x≠0 := fun x h => pos x (mem_insert_of_mem h)
    rw [prod_insert ha,prod_insert ha,weight_mul w (pos a (mem_insert_self ..))
      (prod_ne_zero_iff.mpr pf),ih pf]

/-- The multiplicative potential bounds the remaining abundance ratio. -/
theorem residual {W : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} {w A E : ℕ → ℚ≥0}
    (one : ∀ p,1≤w p) (hw : W≠0) (pr : ∀ p∈S,p.Prime)
    (pos : ∀ p∈S,d p≠0) (bal : (∏ p∈S,d p) ∣ W*(∏ p∈S,p))
    (local_bound : ∀ p∈S,A p*w p ≤ weight w (d p)*E p) :
    (∏ p∈S,A p) ≤ weight w W * (∏ p∈S,E p) := by
  have ps : (∏ p∈S,p)≠0 := prod_ne_zero_iff.mpr (fun p h => (pr p h).ne_zero)
  have pay := weight_dvd one (mul_ne_zero hw ps) bal
  rw [weight_prod w S d pos,weight_mul w hw ps,weight_prod w S (fun p => p)
    (fun p h => (pr p h).ne_zero)] at pay
  have ws : (∏ p∈S,weight w p) = ∏ p∈S,w p :=
    prod_congr rfl (fun p hp => weight_prime _ (pr p hp))
  rw [ws] at pay
  have bounds := Finset.prod_le_prod' local_bound
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib] at bounds
  have nonzero : 0 < ∏ p∈S,w p := prod_pos (fun p _ => lt_of_lt_of_le zero_lt_one (one p))
  apply (le_of_mul_le_mul_right _ nonzero)
  calc
    _ ≤ _ := bounds
    _ ≤ (weight w W * (∏ p∈S,w p))*(∏ p∈S,E p) := by gcongr
    _ = _ := by ac_rfl

#print axioms residual
end Fixed243Mass
