import Mathlib

/-! Uniform rational bounds for the cubic power sums. -/
namespace CubicCantor
open Finset

def traceError (q : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => -q^2
  | n+2 => -q^2 * traceError q (n+1) - q * traceError q n

def traceInt (m : ℕ) : ℕ → ℤ
  | 0 => 3
  | 1 => m
  | 2 => (m:ℤ)^2
  | n+3 => (m:ℤ) * traceInt m (n+2) + traceInt m n

theorem trace_identity {a q : ℝ} {m : ℕ} (hq : a*q=1) (hm : a=(m:ℝ)+q^2) (n : ℕ) :
    a^n + traceError q n = (traceInt m n : ℝ) := by
  have hq2 : a*q^2=q := by linear_combination q*hq
  have h3 : a^3 = (m:ℝ)*a^2+1 := by
    calc a^3 = (m:ℝ)*a^2 + (a*q)^2 := by linear_combination a^2*hm
         _ = _ := by rw [hq]; ring
  have recur (j : ℕ) : traceError q (j+3) = (m:ℝ)*traceError q (j+2)+traceError q j := by
    have r : traceError q (j+2) = -q^2*traceError q (j+1)-q*traceError q j := rfl
    change -q^2*traceError q (j+2)-q*traceError q (j+1) = _
    linear_combination -a*r + traceError q (j+2)*hm + traceError q (j+1)*hq2 + traceError q j*hq
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [traceInt,traceError]
    | 1 => simp [traceInt,traceError]; linarith
    | 2 =>
      simp [traceInt,traceError]
      linear_combination (a+(m:ℝ)-q^2)*hm + 2*hq2
    | j+3 =>
      change _ = (((m:ℤ)*traceInt m (j+2)+traceInt m j:ℤ):ℝ)
      push_cast
      rw [← ih (j+2) (by omega),← ih j (by omega),recur,pow_add a j 3,h3,pow_add a j 2]
      ring

theorem sum_trace_bound {q : ℝ} (hq : 0 ≤ q) (hq8 : q ≤ 1/8) (N : ℕ) :
    ∑ j ∈ range N, |traceError q (j+1)| ≤ 1/3 := by
  have q2 : q^2 ≤ 1/64 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq8) (show 0 ≤ 1/8+q by linarith)]
  induction N with
  | zero => norm_num
  | succ N ih =>
    have prev : ∑ j ∈ range N, |traceError q j| ≤ 2+1/3 := by
      have inc := sum_le_sum_of_subset_of_nonneg (s:=range N) (t:=range (N+1))
        (f:=fun j => |traceError q j|) (range_mono (Nat.le_succ N)) (fun _ _ _ => abs_nonneg _)
      rw [sum_range_succ'] at inc
      simpa [traceError] using (inc.trans (show (∑ j ∈ range N, |traceError q (j+1)|)+|traceError q 0| ≤ 2+1/3 by
        rw [show |traceError q 0|=2 by norm_num [traceError]]; linarith))
    have step (j : ℕ) : |traceError q (j+2)| ≤ q^2*|traceError q (j+1)|+q*|traceError q j| := by
      change |-q^2*traceError q (j+1)-q*traceError q j| ≤ _
      rw [show -q^2*traceError q (j+1)-q*traceError q j =
        -(q^2*traceError q (j+1)+q*traceError q j) by ring, abs_neg]
      calc _ ≤ |q^2*traceError q (j+1)| + |q*traceError q j| := abs_add_le _ _
           _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg q),abs_of_nonneg hq]
    rw [sum_range_succ']
    calc
      _ ≤ (∑ j ∈ range N, (q^2*|traceError q (j+1)|+q*|traceError q j|))+|traceError q 1| :=
        add_le_add (sum_le_sum (fun j _ => step j)) le_rfl
      _ = q^2*(∑ j ∈ range N, |traceError q (j+1)|)+q*(∑ j ∈ range N, |traceError q j|)+q^2 := by
        rw [sum_add_distrib,←mul_sum,←mul_sum]; simp [traceError]
      _ ≤ (1/64)*(1/3)+(1/8)*(2+1/3)+1/64 := by
        gcongr
      _ ≤ _ := by norm_num

end CubicCantor
