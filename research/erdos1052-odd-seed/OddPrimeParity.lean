import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! A number congruent to minus one modulo three has a prime of the same
residue occurring to odd multiplicity. -/
namespace OddPrimeParity

private theorem residue {n : ℕ} (x : ZMod 3) (hx : x.val=n%3) : (n:ZMod 3)=x :=
  ZMod.val_injective 3 (by rw [ZMod.val_natCast,hx])

theorem witness {n : ℕ} (h : n%3=2) :
    ∃ q, q.Prime ∧ q∣n ∧ q%3=2 ∧ Odd (n.factorization q) := by
  classical
  by_contra! bad
  have nz : n≠0 := by omega
  have all (p : ℕ) (mem : p∈n.primeFactors) : (p:ZMod 3)^(n.factorization p)=1 := by
    have prime := Nat.prime_of_mem_primeFactors mem
    have divides := Nat.dvd_of_mem_primeFactors mem
    have nonzero : p%3≠0 := by
      intro z
      have := (Nat.dvd_iff_mod_eq_zero.mpr z).trans divides
      omega
    by_cases one : p%3=1
    · have val : (p:ZMod 3)=1 := residue 1 (by rw [one]; decide)
      simp [val]
    · have r : p%3=2 := by omega
      have val : (p:ZMod 3)=-1 := residue (-1) (by rw [r]; decide)
      have ev : Even (n.factorization p) := by
        apply Nat.not_odd_iff_even.mp
        intro o
        have ho : ¬ Odd (n.factorization p) := by simpa using bad p prime divides r
        exact ho o
      simp [val,ev.neg_one_pow]
  have prod : (∏ p ∈ n.primeFactors,p^n.factorization p)=n := Nat.prod_factorization_pow_eq_self nz
  have zn : (n:ZMod 3)=1 := by
    conv_lhs => rw [←prod]
    push_cast
    exact Finset.prod_eq_one all
  have wrong : (n:ZMod 3)=-1 := residue (-1) (by rw [h]; decide)
  exact (by decide : (1:ZMod 3)≠ -1) (zn.symm.trans wrong)

#print axioms witness
end OddPrimeParity
