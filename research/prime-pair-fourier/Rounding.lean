import Mathlib

namespace PrimePairFourier

/-- Error after sampling a Lipschitz trigonometric component and rounding its value. -/
theorem table_error {f : ℝ → ℝ} (hf : ∀ a b, |f a-f b| ≤ |a-b|)
    {x y s e rounded : ℝ} (hs : 0 ≤ s) (hxy : |x-y| ≤ e)
    (hr : |s*f y-rounded| ≤ 1) : |s*f x-rounded| ≤ s*e+1 := by
  calc
    |s*f x-rounded| = |s*(f x-f y)+(s*f y-rounded)| := by congr 1; ring
    _ ≤ |s*(f x-f y)| + |s*f y-rounded| := abs_add_le ..
    _ ≤ s*e+1 := by
      rw [abs_mul, abs_of_nonneg hs]
      exact add_le_add (mul_le_mul_of_nonneg_left ((hf x y).trans hxy) hs) hr

private theorem product_error {x y a b X Y : ℝ} (hx : |x-a| ≤ X) (hy : |y-b| ≤ Y) :
    |x*y-a*b| ≤ X*|b| + Y*|a| + X*Y := by
  have hX : 0 ≤ X := (abs_nonneg _).trans hx
  calc
    |x*y-a*b| = |((x-a)*b+(y-b)*a)+(x-a)*(y-b)| := by congr 1; ring
    _ ≤ (|(x-a)*b|+|(y-b)*a|)+|(x-a)*(y-b)| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ X*|b| + Y*|a| + X*Y := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hy (abs_nonneg _)))
        (mul_le_mul hx hy (abs_nonneg _) hX)

/-- The error used when enclosing the real part of a product of complex sums. -/
theorem real_product_error {z w : ℂ} {a b c d X Y : ℝ}
    (ha : |z.re-a| ≤ X) (hb : |z.im-b| ≤ X)
    (hc : |w.re-c| ≤ Y) (hd : |w.im-d| ≤ Y) :
    |(z*w).re-(a*c-b*d)| ≤ X*(|c|+|d|) + Y*(|a|+|b|) + 2*X*Y := by
  have he : (z*w).re-(a*c-b*d) = (z.re*w.re-a*c) - (z.im*w.im-b*d) := by
    rw [Complex.mul_re]; ring
  rw [he]
  calc
    _ ≤ |z.re*w.re-a*c| + |z.im*w.im-b*d| := abs_sub ..
    _ ≤ (X*|c| + Y*|a| + X*Y) + (X*|d| + Y*|b| + X*Y) :=
      add_le_add (product_error ha hc) (product_error hb hd)
    _ = _ := by ring

end PrimePairFourier
