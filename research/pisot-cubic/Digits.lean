import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_61

/-! Shifting the leading binary digit in the normalized Cantor expansion. -/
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
