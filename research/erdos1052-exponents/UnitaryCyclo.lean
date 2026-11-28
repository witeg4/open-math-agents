import UnitaryBalance
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic

/-! Distinct cyclotomic components of the dyadic seed in the unique-repeated-prime branch. -/
namespace UnitaryCyclo
open Polynomial UnitaryBalance

/-- An even-index cyclotomic factor divides the plus binomial at its half-index. -/
theorem half_factor {e : ℕ} (he : 0<e) :
    cyclotomic (2*e) ℤ ∣ (X:ℤ[X])^e+1 := by
  have pos : 0<2*e := by omega
  let z := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / ((2*e:ℕ):ℂ))
  have prim : IsPrimitiveRoot z (2*e) := Complex.isPrimitiveRoot_exp (2*e) pos.ne'
  rw [cyclotomic_eq_minpoly prim pos]
  apply minpoly.isIntegrallyClosed_dvd (prim.isIntegral pos)
  have sq : (z^e)^2=1 := by
    rw [← pow_mul,Nat.mul_comm e 2]
    exact prim.pow_eq_one
  have neg := (sq_eq_one_iff.mp sq).resolve_left (prim.pow_ne_one_of_pos_of_lt he.ne' (by omega))
  simpa using add_eq_zero_iff_eq_neg.mpr neg

/-- Any prime divisor of such a component reaches the full dyadic seed. -/
theorem reaches_seed {m e q : ℕ} (odd : Odd m) (em : e∣m)
    (h : (q:ℤ)∣(cyclotomic (2*e) ℤ).eval 2) : q∣2^m+1 := by
  have ep : 0<e := Nat.pos_of_dvd_of_pos em (Nat.pos_of_ne_zero (by rintro rfl; simp at odd))
  have ev := Polynomial.eval_dvd (x:=(2:ℤ)) (half_factor ep)
  have small : q∣2^e+1 := by
    have integer : (q:ℤ)∣(2:ℤ)^e+1 := by simpa using h.trans ev
    exact_mod_cast integer
  obtain ⟨k,rfl⟩ := em
  have ko := (Nat.odd_mul.mp odd).2
  rw [pow_mul]
  exact small.trans (by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^e) 1)

/-- In particular, the exceptional two-prime configuration from the
exponent-five desk is impossible as soon as 3 does not divide the exponent. -/
theorem no_exception {n e q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=3)
    (odd : Odd (padicValNat 2 n)) (no3 : ¬3∣padicValNat 2 n)
    (em : e∣padicValNat 2 n) (prime : q.Prime) (qm : q∣padicValNat 2 n) :
    ¬(q:ℤ)∣(cyclotomic (2*e) ℤ).eval 2 := by
  intro h
  have q2 : q≠2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr qm)
  have eq := two_exponent_common perfect only prime q2 qm (reaches_seed odd em h)
  exact no3 (eq ▸ qm)

#print axioms half_factor
#print axioms reaches_seed
#print axioms no_exception

/-- A nonexceptional seed prime determines a unique cyclotomic index by
the multiplicative order of 2 in its residue field. -/
theorem component_order {n e q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=3)
    (odd : Odd (padicValNat 2 n)) (no3 : ¬3∣padicValNat 2 n)
    (em : e∣padicValNat 2 n) (prime : q.Prime) (q2 : q≠2)
    (factor : (q:ℤ)∣(cyclotomic (2*e) ℤ).eval 2) :
    2*e = orderOf (2 : ZMod q) := by
  let _ : Fact q.Prime := ⟨prime⟩
  have bad : ¬q∣2*e := by
    intro h
    rcases prime.dvd_mul.mp h with d|d
    · exact q2 (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left prime.ne_one)
    · exact no_exception perfect only odd no3 em prime (d.trans em) factor
  let _ : NeZero ((2*e:ℕ):ZMod q) := ⟨fun z ↦ bad ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  apply IsPrimitiveRoot.eq_orderOf
  apply Polynomial.isRoot_cyclotomic_iff.mp
  change (cyclotomic (2*e) (ZMod q)).eval 2=0
  have lift := Polynomial.eval_intCast_map (Int.castRingHom (ZMod q)) (cyclotomic (2*e) ℤ) 2
  rw [Polynomial.map_cyclotomic_int] at lift
  simpa using lift.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr factor)

theorem distinct_indices {n e f q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=3)
    (odd : Odd (padicValNat 2 n)) (no3 : ¬3∣padicValNat 2 n)
    (em : e∣padicValNat 2 n) (fm : f∣padicValNat 2 n) (prime : q.Prime) (q2 : q≠2)
    (first : (q:ℤ)∣(cyclotomic (2*e) ℤ).eval 2)
    (second : (q:ℤ)∣(cyclotomic (2*f) ℤ).eval 2) : e=f := by
  have h := (component_order perfect only odd no3 em prime q2 first).trans
    (component_order perfect only odd no3 fm prime q2 second).symm
  omega

#print axioms component_order
#print axioms distinct_indices

end UnitaryCyclo
