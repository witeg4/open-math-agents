import Fixed243Search
import Mathlib.Data.Nat.Prime.Basic

/-! Coverage of all available-label divisors and exact recovery of residual labels. -/
namespace Fixed243Divisors
open Fixed243Search

theorem complete (ps : List ℕ) (pr : ∀ p∈ps,p.Prime) {v : ℕ} (dv : v∣ps.prod) :
    v∈divisors ps := by
  induction ps generalizing v with
  | nil =>
    have eq : v=1 := Nat.dvd_one.mp (by simpa using dv)
    simp [eq,divisors]
  | cons p ps ih =>
    have pp := pr p (by simp)
    have tail : ∀ r∈ps,r.Prime := fun r h => pr r (by simp [h])
    change v∣p*ps.prod at dv
    by_cases hp : p∣v
    · obtain ⟨a,ha⟩ := hp
      rw [ha] at dv
      have ok := ih tail ((Nat.mul_dvd_mul_iff_left pp.pos).mp dv)
      simp [divisors,ha,List.mem_map]
      exact Or.inr ⟨a,ok,Or.inl rfl⟩
    · have ok := ih tail ((pp.coprime_iff_not_dvd.mpr hp).symm.dvd_of_dvd_mul_left dv)
      simp [divisors,ok]

theorem unused_ok (ps : List ℕ) (pr : ∀ p∈ps,p.Prime) {v : ℕ} (dv : v∣ps.prod) :
    (unused ps v).2=1 ∧ (unused ps v).1.prod=v ∧ ∀ p∈(unused ps v).1,p.Prime := by
  induction ps generalizing v with
  | nil =>
    have eq : v=1 := Nat.dvd_one.mp (by simpa using dv)
    simp [eq,unused]
  | cons p ps ih =>
    have pp := pr p (by simp)
    have tail : ∀ r∈ps,r.Prime := fun r h => pr r (by simp [h])
    change v∣p*ps.prod at dv
    by_cases hp : p∣v
    · obtain ⟨a,ha⟩ := hp
      rw [ha] at dv ⊢
      have rest := ih tail ((Nat.mul_dvd_mul_iff_left pp.pos).mp dv)
      simp only [unused,Nat.mul_mod_right,Nat.mul_div_cancel_left _ pp.pos,if_true,
        List.prod_cons,List.mem_cons]
      refine ⟨rest.1,by rw [rest.2.1],?_⟩
      intro r hr
      exact hr.elim (fun eq => eq ▸ pp) (rest.2.2 r)
    · have ok := ih tail ((pp.coprime_iff_not_dvd.mpr hp).symm.dvd_of_dvd_mul_left dv)
      simpa only [unused,if_neg (fun h => hp (Nat.dvd_of_mod_eq_zero h))] using ok

#print axioms complete
#print axioms unused_ok
end Fixed243Divisors
