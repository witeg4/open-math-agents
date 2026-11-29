import Fixed243Potential

/-! Natural numerator and denominator comparisons used by the finite certificate. -/
namespace Fixed243Fractions
open Fixed243Potential

def frac (a b : ℕ) : ℚ≥0 := (a : ℚ≥0)/(b : ℚ≥0)

theorem mul_frac (a b c d : ℕ) : frac a b * frac c d=frac (a*c) (b*d) := by
  simp [frac,div_mul_div_comm]

theorem pow_frac (a b k : ℕ) : (frac a b)^k=frac (a^k) (b^k) := by
  simp [frac,div_pow]

theorem frac_le {a b c d : ℕ} (hb : 0<b) (hd : 0<d) :
    frac a b ≤ frac c d ↔ a*d≤c*b := by
  unfold frac
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  norm_cast

theorem frac_lt {a b c d : ℕ} (hb : 0<b) (hd : 0<d) :
    frac a b < frac c d ↔ a*d<c*b := by
  unfold frac
  rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  norm_cast

theorem ratio_eq {q : ℕ} (hq : 0<q) : ratio q=frac (q+1) q := by
  unfold ratio frac
  push_cast
  have z : (q : ℚ≥0)≠0 := by exact_mod_cast hq.ne'
  field_simp

theorem cap_eq {L : ℕ} (size : 2≤L) : cap L=frac (L+1) (L-1) := by
  obtain ⟨k,rfl⟩ : ∃ k,L=k+2 := ⟨L-2,by omega⟩
  unfold cap frac
  rw [show k+2-1=k+1 by omega]
  push_cast
  field_simp
  ring

theorem ratio_antitone {a b : ℕ} (ha : 0<a) (le : a≤b) :
    ratio b≤ratio a := by
  unfold ratio
  gcongr

#print axioms frac_le
end Fixed243Fractions
