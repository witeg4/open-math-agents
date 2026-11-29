import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace TernaryPrimitiveLayer

/-- Pick the least positive exponent realizing the minus sign. Every other
hit is an odd multiple of this exponent. -/
theorem first_hit {p e : ℕ} (large : 5≤p) (he : 0<e) (seed : p∣3^e+1) :
    ∃ j, 0<j ∧ orderOf (3:ZMod p)=2*j ∧ p∣3^j+1 ∧
      ∃ b, e=j*(2*b+1) := by
  let o := orderOf (3:ZMod p)
  let j := e%o
  have zero := (ZMod.natCast_eq_zero_iff ..).mpr seed
  push_cast at zero
  have neg : (3:ZMod p)^e= -1 := by linear_combination zero
  have sq : (3:ZMod p)^(2*e)=1 := by rw [Nat.mul_comm,pow_mul,neg]; ring
  have dv : o∣2*e := orderOf_dvd_of_pow_eq_one sq
  have ho : 0<o := Nat.pos_of_dvd_of_pos dv (by omega)
  have hit : (3:ZMod p)^j+1=0 := by simpa only [j,o,pow_mod_orderOf] using zero
  have dj : p∣3^j+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hit)
  have hj : 0<j := by
    by_contra! bad
    rw [show j=0 by omega] at dj
    norm_num at dj
    have := Nat.le_of_dvd (by decide : 0<2) dj
    omega
  have low : j<o := Nat.mod_lt _ ho
  have split : j+o*(e/o)=e := Nat.mod_add_div _ _
  have twice : o∣2*j := by
    have ad : o∣2*j+o*(2*(e/o)) := by
      convert dv using 1 <;> nlinarith [split]
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr ad
  obtain ⟨k,hk⟩ := twice
  have eqk : k=1 := by
    have k0 : k≠0 := by rintro rfl; simp at hk; omega
    by_contra h
    have hle := Nat.mul_le_mul_left o (show 2≤k by omega)
    omega
  have eqo : o=2*j := by simpa only [eqk,mul_one] using hk.symm
  refine ⟨j,hj,eqo,dj,e/o,?_⟩
  rw [eqo] at split ⊢
  nlinarith

theorem hit_divides_seed {e j b : ℕ} (he : e=j*(2*b+1)) : 3^j+1∣3^e+1 := by
  have odd : Odd (2*b+1) := ⟨b,rfl⟩
  simpa only [he,pow_mul,one_pow] using (odd.nat_add_dvd_pow_add_pow (x:=3^j) (y:=1))

end TernaryPrimitiveLayer
