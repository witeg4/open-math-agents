import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Small Fermat factors verified by modular squaring and the order of two. -/
namespace FermatOrder

def residue (p : ℕ) : ℕ → ℕ
  | 0 => 2%p
  | t+1 => let x := residue p t; (x*x)%p

theorem correct (p t : ℕ) : residue p t = 2^(2^t)%p := by
  induction t with
  | zero => simp [residue]
  | succ t ih =>
    change (residue p t*residue p t)%p=_
    rw [ih,← Nat.mul_mod, pow_succ 2 t, pow_mul,pow_two]

theorem divides {p t : ℕ} (h : (residue p t+1)%p=0) : p∣2^(2^t)+1 := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rwa [correct,Nat.mod_add_mod] at h

theorem factor_size {q t : ℕ} (pr : q.Prime) (hit : q∣2^(2^t)+1) : 2^(t+1)<q := by
  let _ : Fact q.Prime := ⟨pr⟩
  have q2 : q≠2 := by
    rintro rfl
    have d : 2∣2^(2^t) := dvd_pow_self _ (by positivity)
    omega
  have nz : (2:ZMod q)≠0 := by
    intro z
    have d : q∣2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z)
    exact q2 (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left pr.ne_one)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at z
  have bad : (2:ZMod q)^(2^t)≠1 := by
    intro h
    rw [h] at z
    exact nz (by simpa only [one_add_one_eq_two] using z)
  have neg : (2:ZMod q)^(2^t) = -1 := by linear_combination z
  have full : (2:ZMod q)^(2^(t+1))=1 := by rw [pow_succ 2 t,pow_mul,neg]; norm_num
  have ord : orderOf (2:ZMod q)=2^(t+1) := orderOf_eq_prime_pow bad full
  have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ord] at d
  have pos := pr.one_lt
  have low := Nat.le_of_dvd (by omega : 0<q-1) d
  omega

/-- A divisor of a Fermat number below the square of the least possible
prime factor is certified prime. -/
theorem certified {p t : ℕ} (lo : 2≤p) (hi : p<(2^(t+1)+1)^2)
    (hit : (residue p t+1)%p=0) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo,?_⟩
  intro d d2 upper dp
  have pr := Nat.minFac_prime (by omega : d≠1)
  have div := Nat.minFac_dvd d
  have lower := factor_size pr (div.trans (dp.trans (divides hit)))
  have le := Nat.le_of_dvd (by omega : 0<d) div
  have bound : 2^(t+1)+1≤p.sqrt := by omega
  exact hi.not_ge (Nat.le_sqrt'.mp bound)

#print axioms certified
end FermatOrder
