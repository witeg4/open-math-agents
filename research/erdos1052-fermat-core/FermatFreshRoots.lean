import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace FermatFreshRoots

theorem factor_pow_add {x n q : ℕ} (pr : q.Prime) (oddq : Odd q) (oddn : Odd n)
    (hit : q∣x+1) (cop : ¬q∣x) :
    (x^n+1).factorization q = (x+1).factorization q + n.factorization q := by
  let : Fact q.Prime := ⟨pr⟩
  simpa only [one_pow,Nat.factorization_def _ pr] using
    (padicValNat.pow_add_pow (x:=x) (y:=1) oddq hit cop oddn)

theorem lift_root {x q k : ℕ} (pr : q.Prime) (oddq : Odd q) (hit : q∣x+1) :
    q^(k+1)∣x^(q^k)+1 := by
  have cop : ¬q∣x := fun h => pr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hit)
  have val := factor_pow_add pr oddq (show Odd (q^k) from oddq.pow) hit cop
  rw [pr.factorization_pow,Finsupp.single_eq_same] at val
  have positive := (pr.dvd_iff_one_le_factorization (by omega : x+1≠0)).mp hit
  exact (pr.pow_dvd_iff_le_factorization (by positivity : x^(q^k)+1≠0)).mpr (by omega)

/-- Every sufficiently large odd prime index supplies a root larger than that index. -/
theorem fresh {x s : ℕ} (large : 1<x) (even : 2∣x) (ps : s.Prime) (big : x+1<s) :
    ∃ q : ℕ, q.Prime ∧ s<q ∧ q∣x^s+1 := by
  have odds : Odd s := ps.odd_of_ne_two (by omega)
  obtain ⟨T,eq⟩ : x+1∣x^s+1 := by simpa only [one_pow] using odds.nat_add_dvd_pow_add_pow x 1
  have gain : x<x^s := by simpa using pow_lt_pow_right₀ large (by omega : 1<s)
  have gt : 1<T := by
    by_contra! bad
    interval_cases T <;> simp_all
  let q:=T.minFac
  have pr : q.Prime := Nat.minFac_prime (by omega)
  have dv : q∣T := Nat.minFac_dvd T
  have hit : q∣x^s+1 := eq ▸ dvd_mul_of_dvd_right dv _
  have oddq : Odd q := by
    apply pr.odd_of_ne_two
    intro he
    rw [he] at hit
    have left : 2∣x^s := dvd_pow even ps.ne_zero
    exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right left).mpr hit)
  have cop : ¬q∣x := by
    intro d
    exact pr.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow d ps.ne_zero)).mpr hit)
  have off : ¬q∣x+1 := by
    intro old
    have small := Nat.le_of_dvd (by omega : 0<x+1) old
    have ns : ¬q∣s := fun d => (by omega : q≠s) ((Nat.prime_dvd_prime_iff_eq pr ps).mp d)
    have LTE := factor_pow_add pr oddq odds old cop
    rw [eq,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd ns] at LTE
    have one := (pr.dvd_iff_one_le_factorization (by omega : T≠0)).mp dv
    omega
  let : Fact q.Prime := ⟨pr⟩
  have neg : (x : ZMod q)^s+1=0 := by
    simpa using (ZMod.natCast_eq_zero_iff (x^s+1) q).mpr hit
  have root : (-(x:ZMod q))^s=1 := by rw [odds.neg_pow]; linear_combination -neg
  have diff : -(x : ZMod q)≠1 := by
    intro e
    apply off
    apply (ZMod.natCast_eq_zero_iff (x+1) q).mp
    push_cast
    linear_combination -e
  have order : orderOf (-(x : ZMod q))=s := by
    rcases (Nat.dvd_prime ps).mp (orderOf_dvd_of_pow_eq_one root) with one|right
    · exact (diff (orderOf_eq_one_iff.mp one)).elim
    · exact right
  have nonzero : -(x : ZMod q)≠0 := neg_ne_zero.mpr (fun h => cop ((ZMod.natCast_eq_zero_iff x q).mp h))
  have divides := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [order] at divides
  have qpos := pr.two_le
  exact ⟨q,pr,by have := Nat.le_of_dvd (by omega : 0<q-1) divides; omega,hit⟩

#print axioms fresh
#print axioms lift_root
end FermatFreshRoots
