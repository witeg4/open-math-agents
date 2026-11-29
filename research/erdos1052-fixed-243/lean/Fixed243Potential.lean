import Fixed243Mass
import Mathlib.Data.Nat.Factorization.Basic

/-! A cutoff majorant for all the simple primes in a residual product. -/
namespace Fixed243Potential
open Finset Fixed243Mass

def cap (x : ℕ) : ℚ≥0 := 1+2/((x-1 : ℕ) : ℚ≥0)
def value (p : ℕ) : ℚ≥0 := 1+1/((p-1 : ℕ) : ℚ≥0)
def ratio (p : ℕ) : ℚ≥0 := 1+1/(p : ℚ≥0)
def w (x p : ℕ) : ℚ≥0 := min (value p) (cap x)

theorem one_w (x p : ℕ) : 1≤w x p := by
  unfold w value cap
  exact le_min (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem cap_mono {x p : ℕ} (hx : 2≤x) (xp : x≤p) : cap p ≤ cap x := by
  unfold cap
  gcongr
  · exact_mod_cast (by omega : 0<x-1)

theorem at_large {x p : ℕ} (hx : 2≤x) (xp : x≤p) : w x p=value p := by
  apply min_eq_left
  have bigger : value p≤cap p := by unfold value cap; gcongr <;> norm_num
  exact bigger.trans (cap_mono hx xp)

theorem pay {p : ℕ} (hp : 2≤p) : ratio p * value p = cap p := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  unfold ratio value cap
  rw [show k+2-1=k+1 by omega]
  push_cast
  field_simp
  ring

theorem child_cost {p r : ℕ} (pr : 2≤r) (less : 2*r≤p+1) : cap p≤value r := by
  unfold cap value
  apply add_le_add_right
  apply (div_le_div_iff₀ _ _).mpr
  · norm_cast
    omega
  · exact_mod_cast (by omega : 0<p-1)
  · exact_mod_cast (by omega : 0<r-1)

theorem local_bound {x p D : ℕ} (hx : 2≤x) (large : x≤p) (dn : D≠0) (small : 2*D≤p+1) :
    ratio p*w x p ≤ weight (w x) D * (if D=1 then cap p else 1) := by
  rw [at_large hx large,pay (hx.trans large)]
  by_cases terminal : D=1
  · simp [terminal,weight]
  · rw [if_neg terminal,mul_one]
    let r:=D.minFac
    have prime : r.Prime := Nat.minFac_prime terminal
    have div : r∣D := Nat.minFac_dvd D
    have rp := Nat.le_of_dvd (Nat.pos_of_ne_zero dn) div
    have wc : cap p ≤ w x r := le_min (child_cost prime.two_le (by omega)) (cap_mono hx large)
    rw [←weight_prime (w x) prime] at wc
    exact wc.trans (weight_dvd (one_w x) dn div)

#print axioms local_bound
end Fixed243Potential
