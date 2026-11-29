import OMAReductions.R_oeis_a087707_R1_H2_R1

/-!
# Two complete residue runs of the ceiling map

For c=1,2, a g-step at x with x=c mod 3 replaces 2x+c by 5(2x+c)/3.
Write S(y)=5^v(y/3^v), v=v₃(y), stripping the full run at once.
The two offsets alternate, so a complete pair acts on y=2x+2 by
F(y)=S(S(y)-1)+1. H1 identifies avoiding orbits exactly with those
staying divisible by 3 under F. H2 asks only about F on positive
multiples of 18. The converse below proves that H2 also follows
from the assigned target given H1, including starts outside the
preselected residue classes.
-/

namespace CeilingRunReturn

theorem return_iff {n : ℕ} (hn : 0<n) :
    (∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den=1 ∧ (n:ℚ)<OMA.S_oeis_a087707.f^[m] n) ↔
      ∃ j : ℕ, 3∣(fun x : ℕ => (5*x+2)/3)^[j] n := by
  constructor
  · rintro ⟨m,hd,gt⟩
    cases m with
    | zero => simp at gt
    | succ j =>
      rw [OMA.R_oeis_a087707_R1_H2_R1.iter_f] at hd
      change ((5/3:ℚ)*((fun x : ℕ => (5*x+2)/3)^[j] n : ℕ)).den=1 at hd
      have eq : (5/3:ℚ)*((fun x : ℕ => (5*x+2)/3)^[j] n : ℕ) = ((5*((fun x : ℕ => (5*x+2)/3)^[j] n):ℕ):ℚ)/(3:ℕ) := by push_cast; ring
      rw [eq] at hd
      have dv := (Rat.den_div_natCast_eq_one_iff _ 3 (by decide)).mp hd
      exact ⟨j,(show Nat.Coprime 3 5 by decide).dvd_of_dvd_mul_left dv⟩
  · rintro ⟨j,t,ht⟩
    have ge : n ≤ (fun x : ℕ => (5*x+2)/3)^[j] n := OMA.R_oeis_a087707_R1_H2_R1.iter_ge n j
    have eq : OMA.S_oeis_a087707.f^[j+1] n = ((5*t:ℕ):ℚ) := by
      rw [OMA.R_oeis_a087707_R1_H2_R1.iter_f]
      change (5/3:ℚ)*((fun x : ℕ => (5*x+2)/3)^[j] n:ℕ)=_
      rw [ht]; push_cast; ring
    refine ⟨j+1,by rw [eq,Rat.den_natCast],?_⟩
    rw [eq]
    exact_mod_cast (show n<5*t by omega)

theorem nine {n : ℕ} (ha : (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) n) (hn : 0<n) :
    ∀ j<9, (fun x : ℕ => (5*x+2)/3)^[j] (n%19683)%3≠0 := by
  intro j hj hit
  obtain ⟨i,di⟩ := (return_iff hn).mp (OMA.R_oeis_a087707_R1_H2_R1.settle n j hn hj hit)
  exact ha i (Nat.mod_eq_zero_of_dvd di)

theorem six {n : ℕ} (ha : (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) n) (hn : n%9=8) :
    n%729 ∈ ({17,29,38,107,110,179,188,200,218,227,233,242,299,314,353,389,404,422,431,443,503,515,524,542,557,593,632,647,704,713,719,728}:Finset ℕ) := by
  rcases OMA.R_oeis_a087707_R1.check (n%729) (by omega) with h|h|⟨j,hj,dj⟩
  · have mono : ∀ i ∈ ({10,49,64,121,130,136,145,163,175,184,253,256,325,334,346,364,373,379,388,445,460,499,535,550,568,577,589,649,661,670,688,703}:Finset ℕ), i%3=1 := by decide +kernel
    have m:=mono _ h
    omega
  · exact h
  · have hp := OMA.R_oeis_a087707_R1.iter_periodic (n/729) (n%729) j (by omega)
    rw [Nat.div_add_mod] at hp
    change (fun x : ℕ => (5*x+2)/3)^[j] n=5^j*3^(6-j)*(n/729)+(fun x : ℕ => (5*x+2)/3)^[j] (n%729) at hp
    have p : 3∣3^(6-j) := dvd_pow_self 3 (by omega)
    have q : 3∣(fun x : ℕ => (5*x+2)/3)^[j] n := by
      rw [hp]
      exact dvd_add ((p.mul_left _).mul_right _) (Nat.dvd_of_mod_eq_zero dj)
    exact (ha j (Nat.mod_eq_zero_of_dvd q)).elim

end CeilingRunReturn

namespace OMA.R_oeis_a087707_R1_H2_R1_H2_R1
open CeilingRunReturn

/-- Equivalence between the original residue dynamics and the two-run cofactor dynamics. -/
def H1 : Prop :=
  let g := (fun x : ℕ => (5*x+2)/3)
  let S := (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y)))
  let F := fun y : ℕ => S (S y-1)+1
  ∀ x : ℕ, x%3=2 → ((∀ j : ℕ, (g^[j] x)%3≠0) ↔ ∀ j : ℕ, 3∣F^[j] (2*x+2))

/-- Eventual escape of a pure integer cofactor recurrence started on the multiples of 18. -/
def H2 : Prop :=
  let S := (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y)))
  let F := fun y : ℕ => S (S y-1)+1
  ∀ q : ℕ, 0<q → ∃ j : ℕ, ¬3∣F^[j] (18*q)

theorem main : H1 → H2 → OMA.R_oeis_a087707_R1_H2_R1.H2 := by
  intro shadow escape n hn _ h9 _
  apply (return_iff hn).mpr
  by_contra h
  have avoid : (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) n := by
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
  have avoid : (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) n := (shadow n (by omega)).mpr (by rw [eq]; exact h)
  have hg := parent n p (six avoid h9) h9 (nine avoid p)
  obtain ⟨j,dj⟩ := (return_iff p).mp hg
  exact avoid j (Nat.mod_eq_zero_of_dvd dj)

end OMA.R_oeis_a087707_R1_H2_R1_H2_R1
