import FormalConjectures.Wikipedia.WeighingMatrix

/-! Skew weighing matrices of all weights strictly below a power-of-two order. -/
namespace DyadicWeighing
open WeighingMatrix Matrix

def ExistsSkew (n k : ℕ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ, IsWeighingMatrix k A ∧ A.transpose = -A

private theorem pack {n k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Fin n ≃ ι) (A : Matrix ι ι ℤ)
    (ent : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1)
    (gram : A * A.transpose = (k : ℤ) • 1) (skew : A.transpose = -A) :
    ExistsSkew n k := by
  refine ⟨A.submatrix e e, ⟨fun i j => ent (e i) (e j), ?_⟩, ?_⟩
  · change A.submatrix e e * A.transpose.submatrix e e = _
    rw [submatrix_mul_equiv, gram]
    change (k : ℤ) • (1 : Matrix ι ι ℤ).submatrix e e = _
    rw [submatrix_one_equiv]
  · change A.transpose.submatrix e e = _
    rw [skew]
    rfl

theorem evenLift {n k : ℕ} (h : ExistsSkew n k) : ExistsSkew (n+n) (k+k) := by
  obtain ⟨A,ha,hs⟩ := h
  apply pack finSumFinEquiv.symm (fromBlocks A A A (-A))
  · rintro (i|i) (j|j)
    exacts [ha.1 i j,ha.1 i j,ha.1 i j,ha.neg.1 i j]
  · simp [fromBlocks_transpose,fromBlocks_multiply,ha.2,← fromBlocks_one,fromBlocks_smul]
  · simp [fromBlocks_transpose,hs,fromBlocks_neg]

theorem oddLift {n k : ℕ} (h : ExistsSkew n k) : ExistsSkew (n+n) (k+k+1) := by
  obtain ⟨A,ha,hs⟩ := h
  have diag (i : Fin n) : A i i = 0 := by
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) hs
    change A i i = -(A i i) at hh
    omega
  apply pack finSumFinEquiv.symm (fromBlocks A (A+1) (A-1) (-A))
  · rintro (i|i) (j|j)
    · exact ha.1 i j
    · change (A+1) i j = _ ∨ _; by_cases e : i = j
      · subst j; simp [diag]
      · simpa [Matrix.one_apply,e] using ha.1 i j
    · change (A-1) i j = _ ∨ _; by_cases e : i = j
      · subst j; simp [diag]
      · simpa [Matrix.one_apply,e] using ha.1 i j
    · exact ha.neg.1 i j
  · have gram := ha.2
    rw [hs,mul_neg] at gram
    have sq : A*A = -((k:ℤ) • 1) := by rw [← gram,neg_neg]
    rw [fromBlocks_transpose,fromBlocks_multiply]
    simp only [transpose_add,transpose_sub,transpose_neg,transpose_one,hs,neg_neg]
    rw [← fromBlocks_one,fromBlocks_smul]
    apply fromBlocks_inj.mpr
    simp [mul_add,mul_sub,add_mul,sub_mul,sq,add_smul] <;> abel <;> simp
  · rw [fromBlocks_transpose,fromBlocks_neg]
    simp [hs,sub_eq_add_neg,add_comm]

theorem allDyadic (s k : ℕ) (hk : k < 2^s) : ExistsSkew (2^s) k := by
  induction s generalizing k with
  | zero =>
    simp only [pow_zero] at hk ⊢
    have : k=0 := by omega
    subst k
    exact ⟨0,isWeighingMatrix_zero 1,by simp⟩
  | succ s ih =>
    rw [pow_succ, Nat.mul_two] at hk ⊢
    have half : k/2 < 2^s := by omega
    obtain h|h : k = k/2+k/2 ∨ k = k/2+k/2+1 := by omega
    · exact h ▸ evenLift (ih (k/2) half)
    · exact h ▸ oddLift (ih (k/2) half)

/-- Each binary choice appends a digit to the weight while doubling the order. -/
theorem interval {n w : ℕ} (h : ExistsSkew n w) (s k : ℕ)
    (lo : w * 2^s ≤ k) (hi : k < (w+1) * 2^s) : ExistsSkew (n * 2^s) k := by
  induction s generalizing k with
  | zero =>
    simp only [pow_zero,mul_one] at *
    have : k = w := by omega
    simpa [this] using h
  | succ s ih =>
    simp only [pow_succ,Nat.mul_two,Nat.mul_add] at lo hi ⊢
    have half := ih (k/2) (by omega) (by omega)
    obtain e|e : k = k/2+k/2 ∨ k = k/2+k/2+1 := by omega
    · exact e ▸ evenLift half
    · exact e ▸ oddLift half

/-- Filling the zero diagonal of a skew weighing matrix adds one to the weight. -/
theorem fillDiagonal {n k : ℕ} (h : ExistsSkew n k) :
    ∃ B, IsWeighingMatrix (n := n) (k+1) B := by
  obtain ⟨A,ha,hs⟩ := h
  refine ⟨A+1, ?_, ?_⟩
  · intro i j
    by_cases e : i = j
    · subst j
      have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) hs
      change A i i = -(A i i) at hh
      have d : A i i = 0 := by omega
      simp [d]
    · simpa [Matrix.one_apply,e] using ha.1 i j
  · calc
      (A+1) * (A+1).transpose = A*A.transpose+1 := by
        rw [transpose_add,transpose_one,hs]
        noncomm_ring
      _ = _ := by rw [ha.2]; simp [add_smul]

theorem allDyadicWeights (s k : ℕ) (hk : k ≤ 2^s) :
    ∃ A, IsWeighingMatrix (n := 2^s) k A := by
  cases k with
  | zero => exact ⟨0,isWeighingMatrix_zero _⟩
  | succ k => exact fillDiagonal (allDyadic s k (by omega))

#print axioms DyadicWeighing.allDyadicWeights
#print axioms DyadicWeighing.interval
#print axioms DyadicWeighing.allDyadic

end DyadicWeighing
