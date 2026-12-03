import OMAReductions.R_Bugeaud61_problem_10_61_R1_H1_R1

/-! Integer approximation for all coefficients at least eight, via first differences of Cantor digits. -/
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

namespace CubicCantor
open Bugeaud61 Finset Filter
open scoped Topology

def digit (d : ℕ → Bool) (k : ℕ) : ℝ := if d k then 1 else 0
def shift (d : ℕ → Bool) (k : ℕ) := d (k+1)

theorem digit_mem (d : ℕ → Bool) (k : ℕ) : digit d k = 0 ∨ digit d k = 1 := by
  unfold digit; split <;> simp_all

theorem digits_summable {q : ℝ} (h : 0 ≤ q) (h' : q < 1) (d : ℕ → Bool) :
    Summable (fun k : ℕ => digit d k * q^(k+1)) := by
  apply Summable.of_nonneg_of_le (f:=fun k : ℕ => q^k*q)
  · intro k; rcases digit_mem d k with e|e <;> rw [e] <;> positivity
  · intro k; rcases digit_mem d k with e|e <;> simp [e,pow_succ,mul_nonneg (pow_nonneg h k) h]
  · exact (summable_geometric_of_lt_one h h').mul_right q

theorem cantor_bounds {a : ℝ} (ha : 1<a) (d : ℕ → Bool) :
    0 ≤ cantorPoint a d ∧ cantorPoint a d ≤ 1 := by
  let q := a⁻¹
  have hp : 0 < q := inv_pos.mpr (by linarith)
  have hq : q < 1 := by dsimp [q]; exact inv_lt_one_of_one_lt₀ ha
  change 0 ≤ (a-1)*(∑' k, digit d k*q^(k+1)) ∧ _ ≤ 1
  have hsum := digits_summable hp.le hq d
  constructor
  · apply mul_nonneg (by linarith); apply tsum_nonneg
    intro k; rcases digit_mem d k with e|e <;> rw [e] <;> positivity
  · have upper : (∑' k, digit d k*q^(k+1)) ≤ ∑' k : ℕ, q^k*q := by
      apply hsum.tsum_le_tsum _ ((summable_geometric_of_lt_one hp.le hq).mul_right q)
      intro k; rcases digit_mem d k with e|e <;> simp [e,pow_succ,mul_nonneg (pow_nonneg hp.le k) hp.le]
    calc
      _ ≤ (a-1)*(∑' k : ℕ, q^k*q) := mul_le_mul_of_nonneg_left upper (by linarith)
      _ = 1 := by
        rw [tsum_mul_right,tsum_geometric_of_lt_one hp.le hq]
        dsimp [q]; field_simp <;> first | exact div_self (by linarith) | ring | nlinarith

theorem shift_identity {a : ℝ} (ha : 1 < a) (d : ℕ → Bool) :
    a*(cantorPoint a d - digit d 0) = cantorPoint a (shift d) - digit d 0 := by
  let q := a⁻¹
  have hp : 0 < q := inv_pos.mpr (by linarith)
  have hq : q < 1 := by dsimp [q]; exact inv_lt_one_of_one_lt₀ ha
  have aq : a*q=1 := mul_inv_cancel₀ (by linarith)
  have h := (digits_summable hp.le hq d).tsum_eq_zero_add
  have tail : (∑' k : ℕ, digit d (k+1)*q^(k+1+1)) = (∑' k, digit (shift d) k*q^(k+1))*q := by
    rw [← tsum_mul_right]
    apply tsum_congr; intro k
    change digit d (k+1) * q^(k+1+1) = digit d (k+1)*q^(k+1)*q
    ring
  change a*((a-1)*(∑' k, digit d k*q^(k+1)) - digit d 0) =
    (a-1)*(∑' k, digit (shift d) k*q^(k+1)) - digit d 0
  rw [h,tail,pow_one]
  linear_combination ((a-1)*(digit d 0 + (∑' k, digit (shift d) k*q^(k+1))))*aq

theorem first_error {a : ℝ} (ha : 1<a) (d : ℕ → Bool) :
    |cantorPoint a d-digit d 0| ≤ a⁻¹ := by
  have h := shift_identity ha d
  have b := cantor_bounds ha (shift d)
  have bound : |cantorPoint a (shift d) - digit d 0| ≤ 1 := by
    rcases digit_mem d 0 with e|e <;> rw [e,abs_le] <;> constructor <;> linarith
  rw [← h,abs_mul,abs_of_pos (show 0<a by linarith)] at bound
  rw [← one_div]
  exact (le_div_iff₀ (show 0<a by linarith)).2 (by linarith)

end CubicCantor

namespace CubicCantor
open Bugeaud61 Finset Filter
open scoped Topology

def Near (x B : ℝ) : Prop := ∃ z : ℤ, |x-(z:ℝ)| ≤ B

theorem Near.add {x y B C : ℝ} (hx : Near x B) (hy : Near y C) : Near (x+y) (B+C) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  refine ⟨i+j,?_⟩
  rw [Int.cast_add,show x+y-((i:ℝ)+j)=(x-i)+(y-j) by ring]
  exact (abs_add_le ..).trans (add_le_add hi hj)

theorem Near.mulCoeff {x B c : ℝ} (hx : Near x B) (hc : c = -1 ∨ c=0 ∨ c=1) :
    Near (c*x) B := by
  obtain ⟨i,h⟩ := hx
  rcases hc with rfl|rfl|rfl
  · refine ⟨-i,?_⟩
    rw [Int.cast_neg,show (-1:ℝ)*x - -(i:ℝ) = -(x-i) by ring,abs_neg]
    exact h
  · exact ⟨0,by simpa using (abs_nonneg (x-i)).trans h⟩
  · exact ⟨i,by simpa using h⟩

private theorem diff_digit (d : ℕ → Bool) :
    digit (shift d) 0 - digit d 0 = -1 ∨ digit (shift d) 0 - digit d 0 = 0 ∨
      digit (shift d) 0 - digit d 0 = 1 := by
  rcases digit_mem (shift d) 0 with e|e <;> rcases digit_mem d 0 with h|h <;> norm_num [e,h]

private theorem centered {a : ℝ} (ha : 1<a) (E : ℕ → ℝ)
    (power : ∀ j, Near (a^j) |E j|) (n : ℕ) (d : ℕ → Bool) :
    Near (a^(n+1)*(cantorPoint a d-digit d 0))
      (a⁻¹ + ∑ j ∈ range n, |E (j+1)|) := by
  induction n generalizing d with
  | zero =>
    simp only [zero_add,pow_one,range_zero,sum_empty,add_zero]
    rw [shift_identity ha]
    let c := digit (shift d) 0 - digit d 0
    have hc : c = -1 ∨ c=0 ∨ c=1 := diff_digit d
    have H : Near (cantorPoint a (shift d)-digit (shift d) 0) a⁻¹ :=
      ⟨0,by simpa using first_error ha (shift d)⟩
    have zero : Near (1:ℝ) 0 := ⟨1,by norm_num⟩
    have total := H.add (zero.mulCoeff hc)
    convert total using 1 <;> simp [c]
  | succ n ih =>
    have left := ih (shift d)
    have right := (power (n+1)).mulCoeff (diff_digit d)
    have step := shift_identity ha d
    convert left.add right using 1
    · rw [pow_succ a (n+1),mul_assoc,step]
      ring
    · rw [sum_range_succ]; ring

theorem orbit_near {a : ℝ} {m : ℕ} (hm : 8 ≤ m) (ha : 2<a)
    (root : a^3=(m:ℝ)*a^2+1) (n : ℕ) (d : ℕ → Bool) :
    Near (cantorPoint a d*a^(n+1)) (11/24) := by
  have pos : 0<a := by linarith
  have nz : a≠0 := pos.ne'
  have eqn : a=(m:ℝ)+(a⁻¹)^2 := by field_simp [nz]; nlinarith only [root]
  have h8 : 8 ≤ a := by
    have : (8:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [sq_nonneg a⁻¹]
  have low : 0 ≤ a⁻¹ := inv_nonneg.mpr pos.le
  have high : a⁻¹ ≤ 1/8 := by rw [←one_div]; exact one_div_le_one_div_of_le (by norm_num) h8
  let E := traceError a⁻¹
  have P (j : ℕ) : Near (a^j) |E j| := by
    refine ⟨traceInt m j,?_⟩
    rw [← trace_identity (mul_inv_cancel₀ nz) eqn j]
    simp [E]
  have A := centered (by linarith : 1<a) E P n d
  have D : digit d 0 = -1 ∨ digit d 0 = 0 ∨ digit d 0 = 1 := Or.inr (digit_mem d 0)
  obtain ⟨z,hz⟩ := A.add ((P (n+1)).mulCoeff D)
  refine ⟨z,?_⟩
  rw [show a^(n+1)*(cantorPoint a d-digit d 0)+digit d 0*a^(n+1)=cantorPoint a d*a^(n+1) by ring] at hz
  have bound := sum_trace_bound low high (n+1)
  change ∑ j ∈ range (n+1), |E (j+1)| ≤ 1/3 at bound
  rw [sum_range_succ] at bound
  linarith


end CubicCantor

theorem OMA.solution : OMA.R_Bugeaud61_problem_10_61_R1_H1_R1.H2 := by
  rintro m a hm _ ha root x ⟨d,rfl⟩ n
  exact CubicCantor.orbit_near hm ha root n d
