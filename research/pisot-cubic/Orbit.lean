import Trace
import Digits

/-! A common omitted interval for all cubic coefficients at least eight. -/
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

-- The following two elementary gap lemmas adapt @alexbesp18’s parent reduction.
private theorem frac_avoids {x : ℝ} {z : ℤ} (h : |x - (z : ℝ)| < 47 / 100) :
    Int.fract x ∉ Set.Icc (47 / 100) (53 / 100) := by
  intro hx
  let a : ℤ := ⌊x⌋ - z
  have he : x - (z : ℝ) = Int.fract x + (a : ℝ) := by
    change x - (z : ℝ) = (x - ((⌊x⌋ : ℤ) : ℝ)) + ((⌊x⌋ - z : ℤ) : ℝ)
    push_cast
    ring
  rw [he] at h
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  have hxl : (47 / 100 : ℝ) ≤ Int.fract x := hx.1
  have hxr : Int.fract x ≤ (53 / 100 : ℝ) := hx.2
  by_cases ha : 0 ≤ a
  · have har : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  · have ha' : a ≤ -1 := by omega
    have har : (a : ℝ) ≤ -1 := by exact_mod_cast ha'
    linarith

private theorem not_equidistributed_of_middle_gap {s : ℕ → ℝ}
    (h : ∀ n : ℕ, Int.fract (s n) ∉ Set.Icc (47 / 100) (53 / 100)) :
    ¬ IsEquidistributedModuloOne s := by
  intro he
  have hlim := he (47 / 100) (53 / 100) (by norm_num)
    (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have hzero : (fun n : ℕ => (((range n).filter fun j => Int.fract (s j) ∈
      Set.Icc (47 / 100) (53 / 100)).card : ℝ) / (n : ℝ)) = fun _ => 0 := by
    funext n
    simp [h]
  rw [hzero] at hlim
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  norm_num at heq

theorem large_coefficients {m : ℕ} {a : ℝ} (hm : 8 ≤ m) (ha : 2<a)
    (root : a^3=(m:ℝ)*a^2+1) :
    ∀ x ∈ pisotCantorSet a, ¬ IsEquidistributedModuloOne (fun n : ℕ => x*a^(n+1)) := by
  rintro x ⟨d,rfl⟩
  apply not_equidistributed_of_middle_gap
  intro n
  obtain ⟨z,h⟩ := orbit_near hm ha root n d
  exact frac_avoids (lt_of_le_of_lt h (by norm_num))

#print axioms large_coefficients
end CubicCantor
