import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-! The exact contribution of each odd component to the exponent of three. -/
namespace OddThreeBudget
open Finset

def Balanced (n : ℕ) : Prop :=
  (∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n ∧ 0<n

theorem hits (p e : ℕ) (he : 0<e) :
    3∣1+p^e ↔ p%3=2 ∧ Odd e := by
  have hz : 3∣1+p^e ↔ 1+(p:ZMod 3)^e=0 := by
    simpa using (ZMod.natCast_eq_zero_iff (1+p^e) 3).symm
  have hm : p%3=2 ↔ (p:ZMod 3)=-1 := by
    rw [←ZMod.val_natCast,←(ZMod.val_injective 3).eq_iff]
    rfl
  rw [hz,hm]
  have residues : ∀ x : ZMod 3, x=0 ∨ x=1 ∨ x= -1 := by decide
  rcases residues (p:ZMod 3) with h|h|h
  · simp [h,he.ne']
  · norm_num [h]
    simp [show (2 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ -1 by decide]
  · rw [h]
    by_cases o : Odd e
    · simp [o,o.neg_one_pow]
    · have ev : Even e := Nat.not_odd_iff_even.mp o
      norm_num [ev.neg_one_pow,o]
      decide

theorem local_value (p e : ℕ) (he : 0<e) :
    (1+p^e).factorization 3 =
      if p%3=2 ∧ Odd e then padicValNat 3 (p+1)+padicValNat 3 e else 0 := by
  split
  next yes =>
    have h1 : 3∣p+1 := by omega
    have h0 : ¬3∣p := by omega
    have v := padicValNat.pow_add_pow (p:=3) (x:=p) (y:=1) (by decide : Odd 3) h1 h0 yes.2
    simpa only [Nat.factorization_def _ Nat.prime_three,one_pow,Nat.add_comm 1] using v
  next no => exact Nat.factorization_eq_zero_of_not_dvd (fun dv => no ((hits p e he).mp dv))

def contributing (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => p%3=2 ∧ Odd (n.factorization p))

theorem exact_budget {n : ℕ} (hp : Balanced n) (odd : Odd (padicValNat 2 n)) :
    n.factorization 3 = 1+padicValNat 3 (padicValNat 2 n) +
      ∑ p ∈ contributing n, (padicValNat 3 (p+1) + padicValNat 3 (n.factorization p)) := by
  classical
  have h2 : 2∣n := by
    by_contra no
    have z := padicValNat.eq_zero_of_not_dvd no
    rw [z] at odd
    simpa using odd
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hp.2.ne'⟩
  have v := congrArg (fun k : ℕ => k.factorization 3) (hp.1)
  rw [Nat.factorization_prod_apply (fun p _ => (by positivity : 1+p^n.factorization p ≠ 0)),
      Nat.factorization_mul (by decide : 2≠0) hp.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2),zero_add] at v
  rw [←v,←Finset.add_sum_erase _ _ hm]
  have pos {p : ℕ} (m : p∈n.primeFactors) : 0<n.factorization p :=
    (Nat.prime_of_mem_primeFactors m).factorization_pos_of_dvd hp.2.ne' (Nat.dvd_of_mem_primeFactors m)
  rw [local_value 2 _ (pos hm),Nat.factorization_def _ Nat.prime_two, if_pos ⟨by decide,odd⟩]
  have three : padicValNat 3 (2+1) = 1 := padicValNat_self
  rw [three]
  apply congrArg
  rw [contributing,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p h
  exact local_value _ _ (pos (Finset.mem_of_mem_erase h))

theorem card_budget {n : ℕ} (hp : Balanced n) (odd : Odd (padicValNat 2 n)) :
    1+padicValNat 3 (padicValNat 2 n)+(contributing n).card ≤ n.factorization 3 := by
  rw [exact_budget hp odd]
  apply Nat.add_le_add_left
  calc
    _ = ∑ _p ∈ contributing n, 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hu
      have h := (Finset.mem_filter.mp hu).2.1
      have div : 3∣p+1 := by omega
      have one := one_le_padicValNat_of_dvd (by omega : p+1≠0) div
      omega

theorem one_three {n : ℕ} (hp : Balanced n) (odd : Odd (padicValNat 2 n))
    (one : n.factorization 3=1) :
    ¬3∣padicValNat 2 n ∧
      ∀ p ∈ n.primeFactors.erase 2, p%3=2 → Even (n.factorization p) := by
  have lim := card_budget hp odd
  have empty : contributing n=∅ := Finset.card_eq_zero.mp (by omega)
  constructor
  · intro div
    have := one_le_padicValNat_of_dvd (Odd.pos odd).ne' div
    omega
  · intro p h res
    apply Nat.not_odd_iff_even.mp
    intro e
    have m : p∈contributing n := Finset.mem_filter.mpr ⟨h,res,e⟩
    rw [empty] at m
    exact Finset.notMem_empty p m


theorem seed_divides {n : ℕ} (hp : Balanced n) (odd : Odd (padicValNat 2 n)) :
    2^padicValNat 2 n+1∣n := by
  have h2 : 2∣n := by
    by_contra h
    exact (Odd.pos odd).ne' (padicValNat.eq_zero_of_not_dvd h)
  have m := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hp.2.ne'⟩
  have prod := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) m
  rw [hp.1,Nat.factorization_def _ Nat.prime_two,Nat.add_comm 1] at prod
  have even : 2∣2^padicValNat 2 n := dvd_pow_self _ (Odd.pos odd).ne'
  have cop : Nat.Coprime (2^padicValNat 2 n+1) 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  exact cop.dvd_of_dvd_mul_left prod

#print axioms hits
#print axioms local_value
#print axioms exact_budget
#print axioms one_three
#print axioms seed_divides
end OddThreeBudget
