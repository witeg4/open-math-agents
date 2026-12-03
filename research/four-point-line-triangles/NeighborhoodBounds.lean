import Mathlib

namespace FourPointLineTriangles

/-- Melchior on a vertex subset, allowing a one-line loss for collinear subsets. -/
theorem neighborhood_bound {e pairs cross outside r₂ r₃ r₄ : ℝ}
    (red : e = r₂+3*r₃+6*r₄) (melchior : pairs-e ≥ r₄-r₂-1)
    (mixed : 4*r₂+3*r₃ ≤ cross) (outside_pairs : r₂ ≤ outside) :
    7*e ≤ 6*pairs+cross+3*outside+6 := by linarith

/-- Sum the rooted inequalities and use the union of the neighborhoods of each edge. -/
theorem all_neighborhoods {n m triangles degreeSquares : ℝ}
    (rooted : 7*(3*triangles) ≤ 3*(degreeSquares-2*m) +
      (degreeSquares-6*triangles)+3*(n*m-degreeSquares+3*triangles)+6*n)
    (degree_bound : degreeSquares ≤ n*m+3*triangles) :
    15*triangles ≤ (4*n-6)*m+6*n := by linarith

/-- `t₂` and `t₄` count ordinary and four-point lines. The geometric inputs
are Melchior's inequality and the unique line through every pair of points. -/
theorem edge_budget {n m t₂ t₃ t₄ : ℝ} (h₃ : 0 ≤ t₃)
    (pair_count : n*(n-1)/2=t₂+3*t₃+6*t₄) (red : m=6*t₄)
    (melchior : t₄+3 ≤ t₂) : 7*m ≤ 3*n*(n-1)-18 := by linarith

/-- The factor 4/35 is strictly less than 1/8, uniformly for n ≥ 5. -/
theorem triangle_density {n m triangles : ℝ} (size : 5 ≤ n) (edges : 0 ≤ m)
    (budget : 7*m ≤ 3*n*(n-1)-18) (summed : 15*triangles ≤ (4*n-6)*m+6*n) :
    35*triangles < 4*n^3 := by
  have hn : 0 ≤ n := by linarith
  have hb := mul_le_mul_of_nonneg_left budget hn
  nlinarith [mul_nonneg hn (show 0 ≤ n-5 by linarith)]

end FourPointLineTriangles
