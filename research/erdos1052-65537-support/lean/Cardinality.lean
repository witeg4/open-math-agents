import Mathlib

namespace EightSupport
open Finset

theorem one_plus_sum (S : Finset ℕ) (f : ℕ → ℚ) (nn : ∀ x∈S,0 ≤ f x) :
    1+∑ x∈S,f x  ≤  ∏ x∈S,(1+f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S fresh ih =>
    have an:=nn a (mem_insert_self ..)
    have rest : ∀ x∈S,0 ≤ f x := fun x m => nn x (mem_insert_of_mem m)
    have h:=ih rest
    have sn : 0 ≤ ∑ x∈S,f x := sum_nonneg rest
    rw [sum_insert fresh,prod_insert fresh]
    nlinarith [mul_nonneg an sn,mul_nonneg an (sub_nonneg.mpr h)]

theorem reciprocal_sum (S : Finset ℕ) (f : ℕ → ℚ) (nn : ∀ x∈S,0 ≤ f x) :
    (1-∑ x∈S,f x)*(∏ x∈S,(1+f x)) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S fresh ih =>
    have an:=nn a (mem_insert_self ..)
    have rest : ∀ x∈S,0 ≤ f x := fun x m => nn x (mem_insert_of_mem m)
    have h:=ih rest
    let s := ∑ x∈S,f x
    let P := ∏ x∈S,(1+f x)
    have sn : 0 ≤ s := sum_nonneg rest
    have pn : 0 ≤ P := prod_nonneg (fun x m => by linarith [rest x m])
    have step : (1-(f a+s))*(1+f a) ≤ 1-s := by nlinarith [mul_nonneg an sn,sq_nonneg (f a)]
    rw [sum_insert fresh,prod_insert fresh]
    change (1-(f a+s))*((1+f a)*P) ≤ 1
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right step pn).trans h

theorem size {S : Finset ℕ} (safe : ∀ z∈S,S.card+3 ≤ z)
    (upper : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (high : (5001/5000:ℚ)<∏ z∈S,(1+5/(z:ℚ))) :
    S.card ≤ 44 := by
  let f := fun z : ℕ => (5:ℚ)/z
  have fn (z : ℕ) (_ : z∈S) : 0 ≤ f z := by dsimp [f]; positivity
  have low : (1/5001:ℚ)<∑ z∈S,f z := by
    have h:=reciprocal_sum S f fn
    change (5001/5000:ℚ)<∏ z∈S,(1+f z) at high
    by_contra! no
    have coefficient : (5000/5001:ℚ) ≤ 1-∑ z∈S,f z := by linarith
    have pp : 0 ≤ ∏ z∈S,(1+f z) := by linarith
    have bad := mul_le_mul_of_nonneg_right coefficient pp
    linarith
  let c : ℚ := (S.card+3:ℚ)/5
  have cp : 0<c := by dsimp [c]; positivity
  have bound : 1 + c*(∑ z∈S,f z)  ≤  2101/2097 := by
    rw [mul_sum]
    refine (one_plus_sum S (fun z => c*f z) (fun z m => mul_nonneg cp.le (fn z m))).trans ?_
    refine (prod_le_prod (fun z m => by have := mul_nonneg cp.le (fn z m); linarith) ?_).trans upper
    intro z zm
    have size : (S.card:ℚ)+3 ≤ z := by exact_mod_cast safe z zm
    have den : 0<(z:ℚ)-2-S.card := by linarith
    have cz : (0:ℚ) ≤ S.card := by positivity
    have zp : 0 < (z:ℚ) := by linarith
    change 1+((S.card:ℚ)+3)/5*(5/z)  ≤  ((z:ℚ)+1)/(z-2-S.card)
    field_simp [den.ne',zp.ne']
    nlinarith [sq_nonneg (S.card:ℚ)]
  have strictly := mul_lt_mul_of_pos_left low cp
  dsimp [c] at strictly bound
  by_contra! large
  have big : (45:ℚ) ≤ S.card := by exact_mod_cast large
  linarith
#print axioms size
end EightSupport
