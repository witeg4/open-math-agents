import OMAReductions.R_Erdos1052_erdos_1052_R2

namespace CrossOrderLift
theorem residue_prime {n : ℕ} (h : n%3=2) : ∃ p : ℕ,p.Prime ∧ p∣n ∧ p%3=2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl _,h⟩
  | mul a b ha hb =>
    rw [Nat.mul_mod] at h
    have c : a%3=2 ∨ b%3=2 := by
      by_contra! neither
      have ca : a%3=0 ∨ a%3=1 := by omega
      have cb : b%3=0 ∨ b%3=1 := by omega
      rcases ca with ca|ca <;> rcases cb with cb|cb <;> rw [ca,cb] at h <;> omega
    rcases c with c|c
    · obtain ⟨p,hp,da,r⟩ := ha c
      exact ⟨p,hp,da.trans (dvd_mul_right a b),r⟩
    · obtain ⟨p,hp,db,r⟩ := hb c
      exact ⟨p,hp,db.trans (dvd_mul_left b a),r⟩

theorem paired {N p : ℕ} (rN : N%3=1) (rp : p%3=2) (d : p∣N) (sq : ¬p^2∣N) :
    ∃ s : ℕ,s.Prime ∧ s∣N ∧ s%3=2 ∧ s≠p := by
  obtain ⟨v,hv⟩ := d
  have rv : v%3=2 := by
    rw [hv,Nat.mul_mod,rp] at rN
    omega
  obtain ⟨s,sp,sv,sr⟩ := residue_prime rv
  refine ⟨s,sp,sv.trans (hv ▸ dvd_mul_left _ _),sr,?_⟩
  rintro rfl
  apply sq
  rw [hv,pow_two]
  exact Nat.mul_dvd_mul_left _ sv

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
  obtain ⟨q,qp,qd,qr,qn⟩ := paired r wr hv (fun d => no (d.trans dv))
  have q2 : q≠2 := by rintro rfl; dsimp [v] at qd; omega
  exact qn (unique q qp q2 qr (qd.trans dv))


theorem lift_at_cross_divisor {n z w j : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (zr : z%6=5) (zp : z.Prime)
    (jpos : 0<j) (je : Even j) (wp : w.Prime) (w2 : w≠2) (wr : w%3=2)
    (wd : w∣z^j+1) (component : z^j+1∣2*n)
    (occupied5 : ¬5∣z^j+1)
    (occupied3 : ∀ q : ℕ,q.Prime → q∣n → q≠5 → ¬3∣q^n.factorization q+1)
    (two : ∀ q : ℕ,q.Prime → q≠2 → q^2∣n → q=w ∨ q=z) :
    w^2∣z^j+1 := by
  apply square_required (Or.inr zr) je wp w2 wr wd
  intro q qp q2 qr qd
  have q5 : q≠5 := fun h => occupied5 (h ▸ qd)
  have qn : q∣n := ((Nat.coprime_primes qp Nat.prime_two).mpr q2).dvd_of_dvd_mul_left (qd.trans component)
  have qsq : q^2∣n := by
    by_contra no
    have lo := qp.factorization_pos_of_dvd hn.2.ne' qn
    have hi := mt (qp.pow_dvd_iff_le_factorization hn.2.ne').mpr no
    have one : n.factorization q=1 := by omega
    have c := occupied3 q qp qn q5
    rw [one,pow_one] at c
    apply c
    omega
  apply (two q qp q2 qsq).resolve_right
  rintro rfl
  have one : q∣1 := (Nat.dvd_add_right (dvd_pow_self q jpos.ne')).mp qd
  exact qp.not_dvd_one one

#print axioms lift_at_cross_divisor
end CrossOrderLift
