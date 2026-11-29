import Paired

namespace EightEvenComponent

/-- An odd prime of residue two that is the only such odd prime divisor
of an even-exponent component occurs at least twice in that component. -/
theorem square_required {z w j : ℕ} (zw : z%6=1 ∨ z%6=5) (je : Even j)
    (wp : w.Prime) (w2 : w≠2) (wr : w%3=2) (wd : w∣z^j+1)
    (unique : ∀ q : ℕ, q.Prime → q≠2 → q%3=2 → q∣z^j+1 → q=w) :
    w^2 ∣ z^j+1 := by
  obtain ⟨h,hh⟩ := je
  have zz : z^2 % 12=1 := by
    rw [pow_two,Nat.mul_mod]
    have options : z%12=1 ∨ z%12=5 ∨ z%12=7 ∨ z%12=11 := by omega
    rcases options with eq|eq|eq|eq <;> rw [eq] <;> decide
  have rem : z^j % 12=1 := by
    have exp : j=2*h := by omega
    rw [exp,pow_mul,Nat.pow_mod,(show z^2%12=1 from zz),one_pow]
    decide
  let v := (z^j+1)/2
  have split : z^j+1=2*v := by dsimp [v]; omega
  have dv : v∣z^j+1 := ⟨2,by rw [split,Nat.mul_comm]⟩
  have hv : w∣v := (wp.dvd_mul.mp (split ▸ wd)).resolve_left (fun d =>
    w2 ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_two).mp d))
  have r : v%3=1 := by dsimp [v];omega
  by_contra no
  obtain ⟨q,qp,qd,qr,qn⟩ := EightPair.paired r wr hv (fun d => no (d.trans dv))
  have q2 : q≠2 := by rintro rfl; dsimp [v] at qd; omega
  exact qn (unique q qp q2 qr (qd.trans dv))

end EightEvenComponent
