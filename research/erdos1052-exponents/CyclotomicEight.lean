import UnitaryCyclo
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Squarefree

/-! A prime congruent to three modulo eight in every squarefree-index component
of an odd binary seed. The special-root argument was proposed by aroth01. -/
namespace CyclotomicEight
open Polynomial Finset

noncomputable def value (d : ℕ) : ℤ := (cyclotomic (2*d) ℤ).eval 2
noncomputable def residue (d : ℕ) : ZMod 8 := (cyclotomic (2*d) (ZMod 8)).eval 2

theorem value_cast (d : ℕ) : (value d : ZMod 8)=residue d := by
  have h := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 8)) (cyclotomic (2*d) ℤ) 2
  rw [Polynomial.map_cyclotomic_int] at h
  simpa [value,residue] using h.symm

theorem squarefree_residue (S : Finset ℕ) (pr : ∀ p∈S, p.Prime ∧ p≠2) :
    residue (∏ p∈S,p)=3 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [residue,cyclotomic_two] <;> decide
  | @insert p S hp ih =>
    have h := pr p (mem_insert_self _ _)
    have hpS : ∀ q∈S, q.Prime ∧ q≠2 := fun q hq => pr q (mem_insert_of_mem hq)
    have previous := ih hpS
    let d := ∏ q∈S,q
    have dpos : 0<d := prod_pos fun q hq => (hpS q hq).1.pos
    have dprime : ¬p∣d := by
      intro dv
      have inside : p∈d.primeFactors := Nat.mem_primeFactors.mpr ⟨h.1,dv,dpos.ne'⟩
      rw [show d.primeFactors=S from Nat.primeFactors_prod fun q hq => (hpS q hq).1] at inside
      exact hp inside
    have not2 : ¬p∣2 := fun dv => h.2 (((Nat.dvd_prime Nat.prime_two).mp dv).resolve_left h.1.ne_one)
    have cop : ¬p∣2*d := fun dv => (h.1.dvd_mul.mp dv).elim not2 dprime
    have eq := congrArg (Polynomial.eval (2:ZMod 8)) (cyclotomic_expand_eq_cyclotomic_mul h.1 cop (ZMod 8))
    rw [expand_eval,eval_mul] at eq
    have pbig : 3≤p := by have := h.1.two_le; omega
    have zero : (2:ZMod 8)^p=0 := by
      rw [show p=3+(p-3) by omega,pow_add]
      rw [show (2:ZMod 8)^3=0 by decide,zero_mul]
    have one : (cyclotomic (2*d) (ZMod 8)).eval 0=1 := by
      rw [← coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (by omega)]
    change residue d=3 at previous
    change (cyclotomic (2*d) (ZMod 8)).eval ((2:ZMod 8)^p) =
      (cyclotomic (2*d*p) (ZMod 8)).eval 2 * residue d at eq
    rw [zero,one,previous] at eq
    have inverse : (3:ZMod 8)*3=1 := by decide
    have result := congrArg (fun x : ZMod 8 => x*3) eq
    simp only [one_mul,mul_assoc,inverse,mul_one] at result
    rw [prod_insert hp]
    change (cyclotomic (2*(p*d)) (ZMod 8)).eval 2=3
    rw [show 2*(p*d)=2*d*p by ring]
    simpa only [Nat.mul_assoc] using result.symm

theorem seed_class {m q : ℕ} (odd : Odd m) (pr : q.Prime) (hit : q∣2^m+1) :
    q%8=1 ∨ q%8=3 := by
  let _ : Fact q.Prime := ⟨pr⟩
  have mpos : m≠0 := by rintro rfl; simp at odd
  have d : 2∣2^m := dvd_pow_self 2 mpos
  have q2 : q≠2 := by
    rintro rfl
    omega
  obtain ⟨k,rfl⟩ := odd
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at z
  have neg : (2 : ZMod q)^(2*k+1) = -1 := by linear_combination z
  apply (ZMod.exists_sq_eq_neg_two_iff q2).mp
  refine ⟨(2:ZMod q)^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=(2*k+1)+1 by omega,pow_succ,neg]
  ring

theorem special {m d : ℕ} (odd : Odd m) (dm : d∣m) (res : residue d=3) :
    ∃ q : ℕ, q.Prime ∧ (q:ℤ)∣value d ∧ q%8=3 := by
  let x := (value d).toNat
  have positive : 0<value d := cyclotomic_pos' _ (by decide)
  have cast : (x:ℤ)=value d := Int.toNat_of_nonneg positive.le
  have xpos : x≠0 := by intro z; rw [z] at cast; omega
  by_contra! no
  have collapse (L : List ℕ) (all : ∀ q∈L,(q:ZMod 8)=1) : (L.prod : ZMod 8)=1 := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.prod_cons,Nat.cast_mul]
      rw [all a List.mem_cons_self,ih (fun q hq => all q (List.mem_cons_of_mem _ hq)),one_mul]
  have each (q : ℕ) (mem : q∈x.primeFactorsList) : (q:ZMod 8)=1 := by
    have pr := Nat.prime_of_mem_primeFactorsList mem
    have dv := Nat.dvd_of_mem_primeFactorsList mem
    have di : (q:ℤ)∣value d := by rw [← cast]; exact_mod_cast dv
    have seed := UnitaryCyclo.reaches_seed odd dm di
    have one := (seed_class odd pr seed).resolve_right (no q pr di)
    exact (ZMod.natCast_eq_natCast_iff q 1 8).mpr (by simpa [Nat.ModEq] using one)
  have eq := collapse x.primeFactorsList each
  rw [Nat.prod_primeFactorsList xpos] at eq
  have ex : (x:ZMod 8)=3 := by exact_mod_cast (show ((x:ℤ):ZMod 8)=3 by rw [cast,value_cast,res])
  exact (by decide : (1:ZMod 8)≠3) (eq.symm.trans ex)

#print axioms squarefree_residue
#print axioms special
end CyclotomicEight
