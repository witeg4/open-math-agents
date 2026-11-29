import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-! Count the distinct prime-power indices by the multiplicities of their bases. -/
namespace OddIndexCount
open Finset
open scoped Classical

noncomputable def primePowers (a : ℕ) : Finset ℕ :=
  a.divisors.filter fun d => ∃ l k : ℕ, l.Prime ∧ Odd l ∧ l%3=2 ∧ d=l^(k+1)

theorem count {a : ℕ} (odd : Odd a) :
    (primePowers a).card =
      ∑ p ∈ a.primeFactors.filter (fun p => p%3=2), a.factorization p := by
  classical
  let P:=a.primeFactors.filter (fun p => p%3=2)
  let pairs : Finset (Sigma (fun _ : ℕ => ℕ)) := P.sigma (fun p => range (a.factorization p))
  let f (s : Sigma (fun _ : ℕ => ℕ)) := s.1^(s.2+1)
  have inj : Set.InjOn f (pairs : Set _) := by
    rintro ⟨p,j⟩ hx ⟨q,k⟩ hy same
    have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hx).1).1
    have qq := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hy).1).1
    change p^(j+1)=q^(k+1) at same
    have dv : p∣q^(k+1) := same ▸ dvd_pow_self p (Nat.succ_ne_zero j)
    have eq : p=q := (Nat.prime_dvd_prime_iff_eq pp qq).mp (pp.dvd_of_dvd_pow dv)
    subst q
    have jk := Nat.succ.inj (Nat.pow_right_injective pp.two_le same)
    subst k
    rfl
  have full : pairs.image f=primePowers a := by
    ext d
    constructor
    · intro h
      obtain ⟨⟨p,j⟩,mem,rfl⟩:=mem_image.mp h
      obtain ⟨pm,jm⟩:=mem_sigma.mp mem
      obtain ⟨inside,res⟩:=mem_filter.mp pm
      have pr:=Nat.prime_of_mem_primeFactors inside
      have p2 : p≠2 := fun eq => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (eq ▸ Nat.dvd_of_mem_primeFactors inside))
      have hi : j<a.factorization p:=mem_range.mp jm
      have div:= (pr.pow_dvd_iff_le_factorization odd.pos.ne').mpr (show j+1≤a.factorization p by omega)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨div,odd.pos.ne'⟩,p,j,pr,pr.odd_of_ne_two p2,res,rfl⟩
    · intro h
      obtain ⟨dm,p,j,pr,_,res,eq⟩:=mem_filter.mp h
      have div : p^(j+1)∣a := eq ▸ (Nat.mem_divisors.mp dm).1
      have hi := (pr.pow_dvd_iff_le_factorization odd.pos.ne').mp div
      have inside := Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (Nat.succ_ne_zero j)).trans div,odd.pos.ne'⟩
      exact mem_image.mpr ⟨⟨p,j⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨inside,res⟩,mem_range.mpr (show j<a.factorization p by omega)⟩,eq.symm⟩
  rw [←full,card_image_of_injOn inj]
  simp [pairs,P,Finset.card_sigma]
#print axioms count
end OddIndexCount
