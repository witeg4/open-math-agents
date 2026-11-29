import Return
namespace CeilingRuns

theorem record_prefix : ∀ j<90, (g^[j] 2650403116541123)%3 ≠ 0 := by decide +kernel

theorem record_terminal : g^[90] 2650403116541123=245301045387552339137110038794023437 := by decide +kernel

theorem record_value : OMA.S_oeis_a087707.f^[91] ((2650403116541123 : ℕ) : ℚ)=408835075645920565228516731323372395 := by
  change OMA.S_oeis_a087707.f^[90+1] ((2650403116541123 : ℕ) : ℚ)=_
  rw [OMA.R_oeis_a087707_R1_H2_R1.iter_f]
  change (5/3:ℚ)*(g^[90] 2650403116541123 : ℕ)=_
  rw [record_terminal]
  norm_num

theorem record_minimal (m : ℕ) (lo : 0 < m) (hi : m < 91) :
    (OMA.S_oeis_a087707.f^[m] ((2650403116541123 : ℕ) : ℚ)).den≠1 := by
  cases m with
  | zero => omega
  | succ j =>
    intro h
    rw [OMA.R_oeis_a087707_R1_H2_R1.iter_f] at h
    let u:=g^[j] 2650403116541123
    change ((5/3:ℚ)*(u:ℕ)).den=1 at h
    have eq : (5/3:ℚ)*(u:ℕ)=((5*u:ℕ):ℚ)/(3:ℕ) := by push_cast;ring
    rw [eq] at h
    have dvd := (Rat.den_div_natCast_eq_one_iff _ 3 (by decide)).mp h
    have q := (show Nat.Coprime 3 5 by decide).dvd_of_dvd_mul_left dvd
    exact record_prefix j (by omega) (Nat.mod_eq_zero_of_dvd q)

end CeilingRuns
