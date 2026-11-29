import Return
namespace OMA.R_oeis_a087707_R1_H2_R1_H2_R1
open CeilingRuns

/-- The local dynamics of avoiding residue zero, expressed using two completed constant-residue runs. -/
def H1 : Prop := ∀ x : ℕ, x%3=2 → (Avoid x ↔ ∀ j : ℕ, 3∣turn^[j] (2*x+2))

/-- Each positive multiple of 18 eventually leaves the multiples of three under cofactor iteration. -/
def H2 : Prop := ∀ q : ℕ, 0<q → ∃ j : ℕ, ¬3∣turn^[j] (18*q)

theorem main : H1 → H2 → OMA.R_oeis_a087707_R1_H2_R1.H2 := by
  intro shadow escape n hn _ h9 _
  apply (return_iff hn).mpr
  by_contra h
  have avoid : Avoid n := by
    intro j e
    exact h ⟨j,Nat.dvd_of_mod_eq_zero e⟩
  let q := (n+1)/9
  have eq : 2*n+2=18*q := by dsimp [q]; omega
  obtain ⟨j,hj⟩ := escape q (by dsimp [q]; omega)
  exact hj (eq ▸ (shadow n (by omega)).mp avoid j)

theorem converse (shadow : H1) (parent : OMA.R_oeis_a087707_R1_H2_R1.H2) : H2 := by
  intro q hq
  by_contra h
  push Not at h
  let n := 9*q-1
  have h9 : n%9=8 := by dsimp [n]; omega
  have p : 0<n := by dsimp [n]; omega
  have eq : 2*n+2=18*q := by dsimp [n]; omega
  have avoid : Avoid n := (shadow n (by omega)).mpr (by rw [eq]; exact h)
  have hg := parent n p (six avoid h9) h9 (nine avoid p)
  obtain ⟨j,dj⟩ := (return_iff p).mp hg
  exact avoid j (Nat.mod_eq_zero_of_dvd dj)

end OMA.R_oeis_a087707_R1_H2_R1_H2_R1
