import Mathlib

namespace EightUpper
open Finset

theorem third {S : Finset ℕ} {r b u k : ℕ} (w : 65537∈S) (rm : r∈S) (rw' : r≠65537)
    (lo : b≤r) (bp : 0<b) (up : 0<u) (card : S.card≤k)
    (high : (5001/5000:ℚ)<∏ z∈S, (1+5/(z:ℚ)))
    (fail : (1+5/(65537:ℚ))*(1+5/(b:ℚ))*(1+5/(u:ℚ))^(k-2) ≤ 5001/5000) :
    ∃ y∈S,y≠65537 ∧ y≠r ∧ y<u := by
  classical
  let T := (S.erase 65537).erase r
  have re : r∈S.erase 65537 := mem_erase.mpr ⟨rw',rm⟩
  have count : T.card=S.card-1-1 := by
    dsimp [T]
    rw [card_erase_of_mem re,card_erase_of_mem w]
  let f := fun z : ℕ => (1:ℚ)+5/z
  have non (z : ℕ) : 0≤f z := by dsimp [f];positivity
  have mono {v z : ℕ} (vp : 0<v) (vz : v≤z) : f z ≤ f v := by
    have p : (0:ℚ)<v := by exact_mod_cast vp
    have e : (v:ℚ)≤z := by exact_mod_cast vz
    dsimp [f]
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤5) p e]
  by_contra! no
  have above {z : ℕ} (m : z∈T) : u≤z := by
    obtain ⟨zr,zw,zm⟩ := (show z≠r ∧ z≠65537 ∧ z∈S by simpa [T] using m)
    exact no z zm zw zr
  have rows : ∏ z∈T,f z ≤ (f u)^T.card := by
    calc
      ∏ z∈T,f z ≤ ∏ _z∈T, f u := prod_le_prod (fun z _=>non z) (fun _ h=>mono up (above h))
      _ = _ := by simp
  have one : 1≤f u := by
    dsimp [f]
    exact le_add_of_nonneg_right (by positivity)
  have cut : T.card≤k-2 := by omega
  have powbd := pow_le_pow_right₀ one cut
  have left := mul_le_mul (le_refl (f 65537)) (mono bp lo) (non r) (non 65537)
  have merged := mul_le_mul left (rows.trans powbd) (prod_nonneg fun z _=>non z)
    (mul_nonneg (non 65537) (non b))
  have total : (f 65537*f r)*(∏ z∈T,f z)=∏ z∈S,f z := by
    dsimp only [T]
    rw [mul_assoc,mul_prod_erase (S.erase 65537) f re,mul_prod_erase S f w]
  rw [total] at merged
  exact (not_le_of_gt high) (merged.trans fail)

end EightUpper
