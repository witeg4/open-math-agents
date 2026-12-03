import Dyadic

/-! Explicit skew witnesses at order twelve. Masks record the positive and negative entries. -/
namespace DyadicWeighing
open WeighingMatrix Matrix

private def decode (pos neg : Fin 12 → ℕ) : Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j => if (pos i).testBit j.val then 1 else if (neg i).testBit j.val then -1 else 0

private theorem certificate (pos neg : Fin 12 → ℕ) (w : ℕ)
    (skew : ∀ i j, (decode pos neg) j i = -((decode pos neg) i j))
    (gram : ∀ i j, ∑ k, (decode pos neg) i k * (decode pos neg) j k =
      if i = j then (w : ℤ) else 0) : ExistsSkew 12 w := by
  let A := decode pos neg
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    simp only [A,decode]
    split
    · simp
    · split <;> simp
  · ext i j
    simpa [A,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using gram i j
  · ext i j
    exact skew i j

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem seed12w6 : ExistsSkew 12 6 := by
  let p : Fin 12 → ℕ := ![4, 1, 2, 101, 270, 147, 1793, 2628, 3202, 2057, 548, 1042]
  let q : Fin 12 → ℕ := ![618, 2356, 1177, 528, 2080, 1032, 136, 288, 80, 1216, 2368, 896]
  exact certificate p q 6 (by decide +revert) (by decide +revert)

theorem seed12w8 : ExistsSkew 12 8 := by
  let p : Fin 12 → ℕ := ![1028, 513, 2050, 101, 270, 147, 1829, 2646, 3211, 2073, 556, 1074]
  let q : Fin 12 → ℕ := ![874, 2484, 1241, 1808, 2720, 3144, 136, 288, 80, 1218, 2369, 900]
  exact certificate p q 8 (by decide +revert) (by decide +revert)

theorem seed12w9 : ExistsSkew 12 9 := by
  let p : Fin 12 → ℕ := ![1156, 577, 2306, 2151, 1295, 663, 3873, 3668, 3722, 2057, 548, 1042]
  let q : Fin 12 → ℕ := ![634, 2364, 1209, 784, 2208, 1096, 138, 289, 84, 1506, 2513, 972]
  exact certificate p q 9 (by decide +revert) (by decide +revert)

theorem seed12w10 : ExistsSkew 12 10 := by
  let p : Fin 12 → ℕ := ![1156, 577, 2306, 2151, 1295, 663, 3877, 3670, 3723, 2073, 556, 1074]
  let q : Fin 12 → ℕ := ![890, 2492, 1273, 1808, 2720, 3144, 138, 289, 84, 1506, 2513, 972]
  exact certificate p q 10 (by decide +revert) (by decide +revert)

theorem seed12w11 : ExistsSkew 12 11 := by
  let p : Fin 12 → ℕ := ![1156, 577, 2306, 2279, 1359, 919, 3877, 3670, 3723, 2077, 558, 1075]
  let q : Fin 12 → ℕ := ![2938, 3516, 1785, 1808, 2720, 3144, 154, 297, 116, 1506, 2513, 972]
  exact certificate p q 11 (by decide +revert) (by decide +revert)

/-- Every integer weight in the upper third occurs at every dyadic multiple of 12. -/
theorem upperThird (s k : ℕ) (lo : 8 * 2^s ≤ k) (hi : k < 12 * 2^s) :
    ExistsSkew (12 * 2^s) k := by
  by_cases h : k < 9 * 2^s
  · exact interval seed12w8 s k lo h
  by_cases h' : k < 10 * 2^s
  · exact interval seed12w9 s k (by omega) h'
  by_cases h'' : k < 11 * 2^s
  · exact interval seed12w10 s k (by omega) h''
  exact interval seed12w11 s k (by omega) hi

#print axioms upperThird
end DyadicWeighing
