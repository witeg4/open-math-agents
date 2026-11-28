import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Odd primes shared by a prime-power exponent and its unitary successor. -/
namespace UnitaryExponent
open Finset

private lemma frobenius_iter {q : ℕ} [Fact q.Prime] (y : ZMod q) (s : ℕ) :
    y^(q^s)=y := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]

/-- If an odd prime divides x^a+1, its successor valuation is strictly larger
than its valuation in a.  We allow the base x to be any natural number. -/
theorem successor_valuation {q x a : ℕ} (hq : q.Prime) (odd : Odd q)
    (a0 : a≠0) (hit : q∣x^a+1) : padicValNat q a < padicValNat q (x^a+1) := by
  letI : Fact q.Prime := ⟨hq⟩
  let s := padicValNat q a
  have power : q^s ∣ a := (padicValNat_dvd_iff_le a0).mpr le_rfl
  obtain ⟨u,form⟩ := power
  have reform : a=u*q^s := by rw [form,mul_comm]
  let y := x^u
  have eq : x^a=y^(q^s) := by rw [reform,pow_mul]
  have hit' : ((y^(q^s)+1:ℕ):ZMod q)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (eq ▸ hit)
  push_cast at hit'
  rw [frobenius_iter] at hit'
  have base : q∣y+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hit')
  have notdiv : ¬q∣y := by
    intro hy
    have z : (y:ZMod q)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hy
    rw [z,zero_add] at hit'
    exact one_ne_zero hit'
  have lift := padicValNat.pow_add_pow odd (x:=y) (y:=1) base notdiv (odd.pow (n:=s))
  simp only [one_pow] at lift
  have vp : 1≤padicValNat q (y+1) :=
    (padicValNat_dvd_iff_le (by omega : y+1≠0)).mp (by simpa using base)
  have same : padicValNat q (q^s)=s := by simp [padicValNat.pow]
  rw [eq,lift,same]
  change s < _
  omega

theorem square_dvd {q x a : ℕ} (hq : q.Prime) (odd : Odd q) (a0 : a≠0)
    (qa : q∣a) (hit : q∣x^a+1) : q^2∣x^a+1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have exp : 1≤padicValNat q a := (padicValNat_dvd_iff_le a0).mp (by simpa using qa)
  have val := successor_valuation hq odd a0 hit
  exact (padicValNat_dvd_iff_le (by omega : x^a+1≠0)).mpr (by omega)

#print axioms successor_valuation
#print axioms square_dvd
end UnitaryExponent
