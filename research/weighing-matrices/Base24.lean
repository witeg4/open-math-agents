import Dyadic

/-! Skew weighing matrices at all dyadic multiples of 24. Masks record the positive and negative entries. -/
namespace DyadicWeighing
open WeighingMatrix Matrix

private def decode {n : ℕ} (pos neg : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (pos i).testBit j.val then 1 else if (neg i).testBit j.val then -1 else 0

private theorem certificate {n : ℕ} (pos neg : Fin n → ℕ) (w : ℕ)
    (skew : ∀ i j, (decode pos neg) j i = -((decode pos neg) i j))
    (gram : ∀ i j, ∑ k, (decode pos neg) i k * (decode pos neg) j k =
      if i = j then (w : ℤ) else 0) : ExistsSkew n w := by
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

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem seed12w0 : ExistsSkew 12 0 := by
  let p : Fin 12 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let q : Fin 12 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  exact certificate p q 0 (by decide +revert) (by decide +revert)

private theorem seed12w1 : ExistsSkew 12 1 := by
  let p : Fin 12 → ℕ := ![0, 0, 0, 1, 4, 2, 512, 2048, 1024, 0, 0, 0]
  let q : Fin 12 → ℕ := ![8, 32, 16, 0, 0, 0, 0, 0, 0, 64, 256, 128]
  exact certificate p q 1 (by decide +revert) (by decide +revert)

private theorem seed12w2 : ExistsSkew 12 2 := by
  let p : Fin 12 → ℕ := ![0, 0, 0, 1, 4, 2, 513, 2052, 1026, 8, 32, 16]
  let q : Fin 12 → ℕ := ![72, 288, 144, 512, 2048, 1024, 0, 0, 0, 64, 256, 128]
  exact certificate p q 2 (by decide +revert) (by decide +revert)

private theorem seed12w3 : ExistsSkew 12 3 := by
  let p : Fin 12 → ℕ := ![0, 0, 0, 65, 260, 130, 513, 2052, 1026, 9, 36, 18]
  let q : Fin 12 → ℕ := ![584, 2336, 1168, 512, 2048, 1024, 8, 32, 16, 64, 256, 128]
  exact certificate p q 3 (by decide +revert) (by decide +revert)

private theorem seed12w4 : ExistsSkew 12 4 := by
  let p : Fin 12 → ℕ := ![4, 1, 2, 37, 14, 19, 1792, 2624, 3200, 2048, 512, 1024]
  let q : Fin 12 → ℕ := ![42, 52, 25, 16, 32, 8, 128, 256, 64, 1216, 2368, 896]
  exact certificate p q 4 (by decide +revert) (by decide +revert)

private theorem seed12w5 : ExistsSkew 12 5 := by
  let p : Fin 12 → ℕ := ![4, 1, 2, 37, 14, 19, 1793, 2628, 3202, 2056, 544, 1040]
  let q : Fin 12 → ℕ := ![106, 308, 153, 528, 2080, 1032, 128, 256, 64, 1216, 2368, 896]
  exact certificate p q 5 (by decide +revert) (by decide +revert)

private theorem seed12w6 : ExistsSkew 12 6 := by
  let p : Fin 12 → ℕ := ![4, 1, 2, 101, 270, 147, 1793, 2628, 3202, 2057, 548, 1042]
  let q : Fin 12 → ℕ := ![618, 2356, 1177, 528, 2080, 1032, 136, 288, 80, 1216, 2368, 896]
  exact certificate p q 6 (by decide +revert) (by decide +revert)

private theorem seed12w8 : ExistsSkew 12 8 := by
  let p : Fin 12 → ℕ := ![1028, 513, 2050, 101, 270, 147, 1829, 2646, 3211, 2073, 556, 1074]
  let q : Fin 12 → ℕ := ![874, 2484, 1241, 1808, 2720, 3144, 136, 288, 80, 1218, 2369, 900]
  exact certificate p q 8 (by decide +revert) (by decide +revert)

private theorem seed12w9 : ExistsSkew 12 9 := by
  let p : Fin 12 → ℕ := ![1156, 577, 2306, 2151, 1295, 663, 3873, 3668, 3722, 2057, 548, 1042]
  let q : Fin 12 → ℕ := ![634, 2364, 1209, 784, 2208, 1096, 138, 289, 84, 1506, 2513, 972]
  exact certificate p q 9 (by decide +revert) (by decide +revert)

private theorem seed12w10 : ExistsSkew 12 10 := by
  let p : Fin 12 → ℕ := ![1156, 577, 2306, 2151, 1295, 663, 3877, 3670, 3723, 2073, 556, 1074]
  let q : Fin 12 → ℕ := ![890, 2492, 1273, 1808, 2720, 3144, 138, 289, 84, 1506, 2513, 972]
  exact certificate p q 10 (by decide +revert) (by decide +revert)

private theorem seed12w11 : ExistsSkew 12 11 := by
  let p : Fin 12 → ℕ := ![1156, 577, 2306, 2279, 1359, 919, 3877, 3670, 3723, 2077, 558, 1075]
  let q : Fin 12 → ℕ := ![2938, 3516, 1785, 1808, 2720, 3144, 154, 297, 116, 1506, 2513, 972]
  exact certificate p q 11 (by decide +revert) (by decide +revert)

private theorem seed24w14 : ExistsSkew 24 14 := by
  let p : Fin 24 → ℕ := ![524464, 262241, 8390659, 4195334, 2097676, 1048856, 72749, 166006, 82139, 41389, 21302, 140827, 7276561, 11932712, 14168596, 7102730, 11845765, 14254178, 12714309, 8718498, 820305, 1591848, 3155220, 6296202]
  let q : Fin 24 → ℕ := ![1383238, 9080204, 4540120, 10529648, 5266849, 2762435, 1442178, 8979201, 4490784, 10505232, 5253192, 2625732, 8414272, 4246016, 2196736, 1245824, 659776, 276608, 1683458, 3330049, 6512672, 12693520, 8835080, 1007620]
  exact certificate p q 14 (by decide +revert) (by decide +revert)

private theorem seed24w15 : ExistsSkew 24 15 := by
  let p : Fin 24 → ℕ := ![3195648, 6391296, 4527168, 798912, 1597824, 0, 3350578, 6443045, 4628522, 999476, 1740841, 127007, 13108018, 9700901, 11011178, 13631732, 10748329, 8126495, 52402, 100709, 72362, 15668, 27241, 2015]
  let q : Fin 24 → ℕ := ![13315200, 9853248, 11184768, 13847808, 10918464, 8255424, 13156364, 9797656, 11079697, 13643779, 10772486, 8126464, 3148940, 6293848, 4459153, 789763, 1575494, 1984, 205580, 153112, 173137, 213187, 168326, 126976]
  exact certificate p q 15 (by decide +revert) (by decide +revert)

private theorem base12 {w : ℕ} (hw : w < 12) (h : w ≠ 7) : ExistsSkew 12 w := by
  interval_cases w <;> first
  | contradiction
  | exact seed12w0
  | exact seed12w1
  | exact seed12w2
  | exact seed12w3
  | exact seed12w4
  | exact seed12w5
  | exact seed12w6
  | exact seed12w8
  | exact seed12w9
  | exact seed12w10
  | exact seed12w11

theorem base24 (k : ℕ) (hk : k < 24) : ExistsSkew 24 k := by
  by_cases e : k/2 = 7
  · have cases : k = 14 ∨ k = 15 := by omega
    rcases cases with rfl | rfl
    · exact seed24w14
    · exact seed24w15
  · have h := base12 (w := k/2) (by omega) e
    obtain eq|eq : k = k/2+k/2 ∨ k = k/2+k/2+1 := by omega
    · exact eq ▸ evenLift h
    · exact eq ▸ oddLift h

theorem dyadic24 (s k : ℕ) (hk : k < 24 * 2^s) : ExistsSkew (24 * 2^s) k := by
  induction s generalizing k with
  | zero => simpa using base24 k (by simpa using hk)
  | succ s ih =>
    simp only [pow_succ,Nat.mul_two,Nat.mul_add] at hk ⊢
    have h := ih (k/2) (by omega)
    obtain e|e : k = k/2+k/2 ∨ k = k/2+k/2+1 := by omega
    · exact e ▸ evenLift h
    · exact e ▸ oddLift h

theorem allWeights24 (s k : ℕ) (hk : k ≤ 24 * 2^s) :
    ∃ A, IsWeighingMatrix (n := 24 * 2^s) k A := by
  cases k with
  | zero => exact ⟨0,isWeighingMatrix_zero _⟩
  | succ k => exact fillDiagonal (dyadic24 s k (by omega))

#print axioms allWeights24
end DyadicWeighing
