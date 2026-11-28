import ProgressionWindows

/-! Uniform exception counts with an explicit dependence on dyadic accuracy. -/
namespace ProgressionPrecision
open Finset Filter Real RankinFive ProgressionWindows
open scoped Topology

/-- Precision 2^(-b) at near-extremal slack 1/(15·4^b).
The constants U,V do not depend on b or the starting point. -/
theorem precision_count {k q t : ℕ} (hk : 3≤k) (hq : 2≤q) (ht : 2^t<k) :
    ∃ U V : ℝ, 0≤U ∧ 0≤V ∧ ∀ b s m : ℕ,
      ((badWindow k q s m (1/(15*((2:ℝ)^b)^2)) (1/(2:ℝ)^b)).card:ℝ) ≤
        (2*b+4:ℕ) + ((2*b+4:ℕ):ℝ)*(15*((2:ℝ)^b)^2)*(U+V*(m:ℝ)^(1/((t:ℝ)+1))) := by
  obtain ⟨U,V,up,vp,base⟩ := RankinWindows.exceptional_count hk ht hq
  refine ⟨U,V,up,vp,?_⟩
  intro b s m
  let x := (2:ℝ)^b
  let τ := 1/(15*x^2)
  let η := 1/x
  let D := 2*2^b
  let h := 2*b+4
  have xp : 0<x := by dsimp [x]; positivity
  have xone : 1≤x := by dsimp [x]; exact one_le_pow₀ (by norm_num)
  have tp : 0<τ := by dsimp [τ]; positivity
  have small : τ≤1/4 := by
    dsimp [τ]; apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (x-1)]
  have dval : (D:ℝ)=2*x := by dsimp [D,x]; norm_cast
  have hD : 1≤D := by dsimp [D]; exact Nat.mul_pos (by decide) (by positivity)
  have geom : 2≤(D:ℝ)*η := by dsimp [η]; rw [dval]; field_simp; norm_num
  have budget : ((D:ℝ)+1)*(5*τ)≤η := by
    dsimp [τ,η]; rw [dval]; field_simp
    nlinarith [mul_nonneg xp.le (sub_nonneg.mpr xone)]
  have q2 : (2:ℝ)≤q := by exact_mod_cast hq
  have power : 16*x^2 ≤ (q:ℝ)^h := by
    calc
      _ = (2:ℝ)^h := by dsimp [h,x]; rw [pow_add,mul_comm 2 b,pow_mul]; norm_num; ring
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) q2 _
  have mesh : 1/(q:ℝ)^h≤τ := by
    dsimp [τ]; apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [power,sq_nonneg x]
  have fin : ((badWindow k q s m τ η).card:ℝ) ≤
      (h:ℝ)+(RankinWindows.exceptions k q s m h τ).card := by
    exact_mod_cast ProgressionWindows.shifted_count hk hq hD tp small mesh geom budget s m
  have other := base s m h τ
  have unit : τ*(15*x^2)=1 := by dsimp [τ]; field_simp
  have finite := mul_le_mul_of_nonneg_left fin tp.le
  change ((badWindow k q s m τ η).card:ℝ)≤(h:ℝ)+(h:ℝ)*(15*x^2)*(U+V*(m:ℝ)^(1/((t:ℝ)+1)))
  apply le_of_mul_le_mul_left (a:=τ) _ tp
  calc
    _ ≤ τ*h+(h:ℝ)*(U+V*(m:ℝ)^(1/((t:ℝ)+1))) := by nlinarith only [finite,other]
    _ = _ := by linear_combination (h:ℝ)*(U+V*(m:ℝ)^(1/((t:ℝ)+1)))*unit.symm

#print axioms precision_count
end ProgressionPrecision
