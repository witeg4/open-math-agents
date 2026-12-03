import Mathlib
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace ThreeModFourGoldbach

/-- Two admissible residue classes for every target class modulo `m`. -/
theorem local_classes (m r : ℕ) (hm : 0 < m) :
    ∃ a b : ℕ, a.Coprime (4*m) ∧ b.Coprime (4*m) ∧ a%4=3 ∧ b%4=3 ∧
      a+b ≡ 4*r+2 [MOD 4*m] := by
  let L := 4*m
  let t := 2*(4*r+1)
  let X := t^L.factorial
  let a := 2*X + (L-1)
  let b := 4*r+3 + 2*X*(L-1)
  have hL : 0 < L := by dsimp [L]; omega
  have restore : L-1+1=L := by omega
  have hXeven : 2 ∣ X := dvd_trans (show 2 ∣ t from ⟨_,rfl⟩)
    (dvd_pow_self t L.factorial_ne_zero)
  have local_nonzero (p : ℕ) (hp : p.Prime) (pd : p ∣ L) : ¬p ∣ a ∧ ¬p ∣ b := by
    let : Fact p.Prime := ⟨hp⟩
    have hz : (L : ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr pd
    have hminus : ((L-1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L),hz]; simp
    have htc : (t : ZMod p) = 2*(4*(r : ZMod p)+1) := by simp [t]
    have positive : 0 < p-1 := by have := hp.two_le; omega
    obtain ⟨s,hs⟩ := Nat.dvd_factorial positive ((Nat.sub_le p 1).trans (Nat.le_of_dvd hL pd))
    have ha : (a : ZMod p)=2*(X : ZMod p)-1 := by simp [a,hminus,sub_eq_add_neg]
    have hb : (b : ZMod p)=4*(r : ZMod p)+3-2*(X : ZMod p) := by simp [b,hminus,sub_eq_add_neg]
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, ha, hb]
    by_cases zero : (t : ZMod p)=0
    · have hX : (X : ZMod p)=0 := by simp [X,zero,L.factorial_ne_zero]
      rw [hX]; simp only [mul_zero, zero_sub, neg_eq_zero, one_ne_zero, not_false_eq_true,
        sub_zero, true_and]
      intro bad
      rw [htc] at zero
      apply one_ne_zero (α := ZMod p)
      linear_combination (2*(r : ZMod p)+1)*bad - ((r : ZMod p)+1)*zero
    · have hX : (X : ZMod p)=1 := by
        simp only [X,Nat.cast_pow,hs,pow_mul,ZMod.pow_card_sub_one_eq_one zero,one_pow]
      rw [hX]; constructor
      · norm_num
      · intro bad
        apply zero
        rw [htc]
        linear_combination 2*bad
  have ca : a.Coprime L := by
    by_contra h
    obtain ⟨p,hp,pa,pL⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (local_nonzero p hp pL).1 pa
  have cb : b.Coprime L := by
    by_contra h
    obtain ⟨p,hp,pb,pL⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (local_nonzero p hp pL).2 pb
  obtain ⟨v,hv⟩ := hXeven
  have hm4 : (L-1)%4=3 := by dsimp [L]; omega
  have ab : a+b=4*r+2+L*(1+2*X) := by dsimp [a,b]; nlinarith [congrArg (fun z => z*(2*X)) restore]
  refine ⟨a,b,ca,cb,?_,?_,?_⟩
  · dsimp [a]; omega
  · dsimp [b]; rw [Nat.add_mod, Nat.mul_mod (2*X) _, show (2*X)%4=0 by omega]; simp
  · rw [ab]; simp [Nat.ModEq,L]



/-- Lift a pair of admissible classes to distinct arbitrarily large prime summands. -/
theorem lift_classes (m r H a b : ℕ) (hm : 0 < m) (ha : a.Coprime (4*m))
    (hb : b.Coprime (4*m)) (ha4 : a%4=3) (hb4 : b%4=3)
    (hab : a+b ≡ 4*r+2 [MOD 4*m]) :
    ∃ k i j : ℕ, H < k ∧ k ≡ r [MOD m] ∧ i+j+1=k ∧
      H < 4*i+3 ∧ 4*i+3 < 4*j+3 ∧ (4*i+3).Prime ∧ (4*j+3).Prime := by
  have hL : 4*m ≠ 0 := by omega
  obtain ⟨p,hpB,hp,hpa⟩ := Nat.forall_exists_prime_gt_and_modEq (4*H+3) hL ha
  obtain ⟨q,hqB,hq,hqb⟩ := Nat.forall_exists_prime_gt_and_modEq p hL hb
  have d : 4 ∣ 4*m := dvd_mul_right ..
  have hp4 : p%4=3 := Eq.trans (show p%4 = a%4 from Nat.ModEq.of_dvd d hpa) ha4
  have hq4 : q%4=3 := Eq.trans (show q%4 = b%4 from Nat.ModEq.of_dvd d hqb) hb4
  let i := p/4
  let j := q/4
  let k := i+j+1
  have pi : 4*i+3=p := by dsimp [i]; omega
  have qj : 4*j+3=q := by dsimp [j]; omega
  have sum : 4*k+2=p+q := by dsimp [k]; omega
  have kclass : k ≡ r [MOD m] := by
    apply Nat.ModEq.mul_left_cancel' (c := 4) (by decide)
    apply Nat.ModEq.add_right_cancel' 2
    rw [sum]
    exact (hpa.add hqb).trans hab
  refine ⟨k,i,j,?_,kclass,rfl,?_,?_,?_,?_⟩
  · dsimp [k]; omega
  · omega
  · omega
  · rwa [pi]
  · rwa [qj]


/-- Every arithmetic progression of indices contains arbitrarily large successes,
using two different primes both bigger than the requested threshold. -/
theorem every_progression (m r H : ℕ) (hm : 0 < m) :
    ∃ k i j : ℕ, H < k ∧ k ≡ r [MOD m] ∧ i+j+1=k ∧
      H < 4*i+3 ∧ 4*i+3 < 4*j+3 ∧ (4*i+3).Prime ∧ (4*j+3).Prime := by
  obtain ⟨a,b,ha,hb,ha4,hb4,hab⟩ := local_classes m r hm
  exact lift_classes m r H a b hm ha hb ha4 hb4 hab

end ThreeModFourGoldbach
