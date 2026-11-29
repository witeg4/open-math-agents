import OMAReductions.R_oeis_a087707_R1_H2_R1
import Runs

namespace CeilingRuns

theorem return_iff {n : ℕ} (hn : 0<n) :
    (∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den=1 ∧ (n:ℚ)<OMA.S_oeis_a087707.f^[m] n) ↔
      ∃ j : ℕ, 3∣g^[j] n := by
  constructor
  · rintro ⟨m,hd,gt⟩
    cases m with
    | zero => simp at gt
    | succ j =>
      rw [OMA.R_oeis_a087707_R1_H2_R1.iter_f] at hd
      change ((5/3:ℚ)*(g^[j] n : ℕ)).den=1 at hd
      have eq : (5/3:ℚ)*(g^[j] n : ℕ) = ((5*(g^[j] n):ℕ):ℚ)/(3:ℕ) := by push_cast; ring
      rw [eq] at hd
      have dv := (Rat.den_div_natCast_eq_one_iff _ 3 (by decide)).mp hd
      exact ⟨j,(show Nat.Coprime 3 5 by decide).dvd_of_dvd_mul_left dv⟩
  · rintro ⟨j,t,ht⟩
    have ge : n ≤ g^[j] n := OMA.R_oeis_a087707_R1_H2_R1.iter_ge n j
    have eq : OMA.S_oeis_a087707.f^[j+1] n = ((5*t:ℕ):ℚ) := by
      rw [OMA.R_oeis_a087707_R1_H2_R1.iter_f]
      change (5/3:ℚ)*(g^[j] n:ℕ)=_
      rw [ht]; push_cast; ring
    refine ⟨j+1,by rw [eq,Rat.den_natCast],?_⟩
    rw [eq]
    exact_mod_cast (show n<5*t by omega)

theorem nine {n : ℕ} (ha : Avoid n) (hn : 0<n) :
    ∀ j<9, g^[j] (n%19683)%3≠0 := by
  intro j hj hit
  obtain ⟨i,di⟩ := (return_iff hn).mp (OMA.R_oeis_a087707_R1_H2_R1.settle n j hn hj hit)
  exact ha i (Nat.mod_eq_zero_of_dvd di)

theorem six {n : ℕ} (ha : Avoid n) (hn : n%9=8) :
    n%729 ∈ ({17,29,38,107,110,179,188,200,218,227,233,242,299,314,353,389,404,422,431,443,503,515,524,542,557,593,632,647,704,713,719,728}:Finset ℕ) := by
  rcases OMA.R_oeis_a087707_R1.check (n%729) (by omega) with h|h|⟨j,hj,dj⟩
  · have mono : ∀ i ∈ ({10,49,64,121,130,136,145,163,175,184,253,256,325,334,346,364,373,379,388,445,460,499,535,550,568,577,589,649,661,670,688,703}:Finset ℕ), i%3=1 := by decide +kernel
    have m:=mono _ h
    omega
  · exact h
  · have hp := OMA.R_oeis_a087707_R1.iter_periodic (n/729) (n%729) j (by omega)
    rw [Nat.div_add_mod] at hp
    change g^[j] n=5^j*3^(6-j)*(n/729)+g^[j] (n%729) at hp
    have p : 3∣3^(6-j) := dvd_pow_self 3 (by omega)
    have q : 3∣g^[j] n := by
      rw [hp]
      exact dvd_add ((p.mul_left _).mul_right _) (Nat.dvd_of_mod_eq_zero dj)
    exact (ha j (Nat.mod_eq_zero_of_dvd q)).elim

end CeilingRuns
