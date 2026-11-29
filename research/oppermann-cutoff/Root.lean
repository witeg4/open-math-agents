import Mathlib
namespace OppermannCube

def squares (p b : ℕ) : ℕ → ℕ
  | 0 => b%p
  | k+1 => let z:=squares p b k; (z*z)%p

theorem squares_eq (p b k : ℕ) : squares p b k=(b^(2^k))%p := by
  induction k with
  | zero => simp [squares]
  | succ k ih =>
    rw [squares,ih,pow_succ 2 k,pow_mul,pow_two,Nat.mul_mod]
    simp

theorem factor_class {n q b k : ℕ} (hn : 1<n) (pr : q.Prime) (qd : q∣n) (odd : q≠2)
    (h : squares n b k+1=n) : q%2^(k+1)=1 := by
  let : Fact q.Prime := ⟨pr⟩
  have dn : n∣b^(2^k)+1 := by
    rw [squares_eq] at h
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod]
    rw [Nat.mod_eq_of_lt hn,h,Nat.mod_self]
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr (qd.trans dn)
  push_cast at z
  let x:ZMod q:=b
  have neg : x^(2^k) = -1 := eq_neg_of_add_eq_zero_left z
  have b2 : (2:ZMod q)≠0 := by
    intro e
    have d : q∣2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using e)
    exact odd (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left pr.ne_one)
  have bad : x^(2^k)≠1 := by
    intro e
    apply b2
    linear_combination neg-e
  have nz : x≠0 := by
    intro e
    rw [e,zero_pow (by positivity : 2^k≠0)] at neg
    exact (neg_ne_zero.mpr one_ne_zero) neg.symm
  have good : x^(2^(k+1))=1 := by rw [pow_succ,pow_mul,neg];norm_num
  have ord : orderOf x=2^(k+1) := orderOf_eq_prime_pow bad good
  have dvd:=ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at dvd
  have mod1 := ((Nat.modEq_iff_dvd' pr.one_le).mpr dvd).symm
  change q%2^(k+1)=1%2^(k+1) at mod1
  rw [Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))] at mod1
  exact mod1

end OppermannCube
