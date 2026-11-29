import Mathlib.NumberTheory.Fermat
import LucasChecks

namespace CrossProth

theorem divides_of_check {p a e : ℕ} (ok : (TernaryLucas.modAux p e a+1)%p=0) : p∣a^e+1 := by
  apply Nat.dvd_of_mod_eq_zero
  simpa only [TernaryLucas.modular,Nat.mod_add_mod] using ok

/-- A Proth witness forces every prime factor above the square root. -/
theorem proth {p k m a : ℕ} (eqn : p=k*2^(m+1)+1) (kp : 0<k)
    (small : k<2^(m+1)) (ok : (TernaryLucas.modAux p (k*2^m) a+1)%p=0) : p.Prime := by
  have bp : 0<2^(m+1) := Nat.two_pow_pos _
  have pp : 1<p := by nlinarith [Nat.mul_pos kp bp]
  by_contra composite
  let q:=p.minFac
  have qp : q.Prime := Nat.minFac_prime (by omega)
  have qd : q∣p := Nat.minFac_dvd _
  have odd : ¬2∣p := by
    rw [eqn,pow_succ,←Nat.mul_assoc]
    omega
  have q2 : q≠2 := fun h => odd (h ▸ qd)
  have seed : q∣(a^k)^(2^m)+1 := by
    rw [←pow_mul]
    exact qd.trans (divides_of_check ok)
  obtain ⟨b,hb⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 seed
  have bpos : 1≤b := by
    by_contra! he
    have bz : b=0 := by omega
    rw [bz,zero_mul,zero_add] at hb
    exact qp.ne_one hb
  have lo : 2^(m+1)+1 ≤ q := by
    have hil := Nat.mul_le_mul_right (2^(m+1)) bpos
    simpa only [one_mul,←hb] using Nat.add_le_add_right hil 1
  have sq : q^2≤p := Nat.minFac_sq_le_self (by omega) composite
  have sub := Nat.mul_le_mul_right (2^(m+1)) small.le
  have larg := Nat.pow_le_pow_left lo 2
  nlinarith
#print axioms proth
end CrossProth
