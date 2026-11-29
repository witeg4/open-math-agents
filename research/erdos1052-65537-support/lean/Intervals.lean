import Mathlib

namespace EightIntervals
open Finset

theorem interval {S : Finset ℕ} {p y l u : ℕ}
    (py : p≠y) (wp : (65537:ℕ)≠p) (wy : (65537:ℕ)≠y) (s : S={65537,p,y})
    (yp : 5 < y) (pp : 5 < p) (lp : 5 < l) (up : 0 < u)
    (upper : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (lower : (5001/5000:ℚ)<∏ z∈S,(1+5/(z:ℚ)))
    (loFail : (2101/2097:ℚ) < (65538/65532)*(((p:ℚ)+1)/(p-5))*
      (((l:ℚ)+1)/(l-5)))
    (hiFail : (1+5/(65537:ℚ))*(1+5/(p:ℚ))*(1+5/(u:ℚ)) ≤ 5001/5000) :
    l < y ∧ y < u := by
  have card : S.card = 3 := by rw [s]; simp [wp,wy,py]
  rw [card,s,prod_insert (by simp [wp,wy]),prod_pair py] at upper
  rw [s,prod_insert (by simp [wp,wy]),prod_pair py] at lower
  norm_num only [Nat.cast_ofNat] at upper lower
  have yp' : (5:ℚ)<y := by exact_mod_cast yp
  have pp' : (5:ℚ)<p := by exact_mod_cast pp
  have lp' : (5:ℚ)<l := by exact_mod_cast lp
  have up' : (0:ℚ)<u := by exact_mod_cast up
  have mult : 0 ≤ (65538/65532:ℚ)*(((p:ℚ)+1)/(p-5)) :=
    mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))
  constructor
  · by_contra! le
    have le' : (y:ℚ)≤l := by exact_mod_cast le
    have mono : ((l:ℚ)+1)/(l-5) ≤ ((y:ℚ)+1)/(y-5) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    have bad := mul_le_mul_of_nonneg_left mono mult
    norm_num at upper
    have rew (x : ℚ) : x-2-3=x-5 := by ring
    simp only [rew] at upper
    linarith only [upper,loFail,bad,show (65538/65532:ℚ)*(((p:ℚ)+1)/(p-5))*(((y:ℚ)+1)/(y-5)) =
      (65538/65532:ℚ)*((((p:ℚ)+1)/(p-5))*(((y:ℚ)+1)/(y-5))) by ring]
  · by_contra! le
    have le' : (u:ℚ)≤y := by exact_mod_cast le
    have mono := add_le_add_left (div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤5) up' le') 1
    have bad := mul_le_mul_of_nonneg_left mono (by positivity : 0 ≤ (1+5/(65537:ℚ))*(1+5/(p:ℚ)))
    linarith only [lower,hiFail,bad,show (1+5/(65537:ℚ))*(1+5/(p:ℚ))*(1+5/(y:ℚ)) =
      (1+5/(65537:ℚ))*((1+5/(p:ℚ))*(1+5/(y:ℚ))) by ring]
end EightIntervals
