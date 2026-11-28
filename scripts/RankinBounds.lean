import RankinFive
import RankinPolynomial

/-! Transfer the finite Rankin hierarchy to every nonempty interval using the
verified interval subdivision argument in `RankinFive`. -/
namespace RankinBounds
open Finset Polynomial RankinPolynomial Real

/-- Shift a zero-based polynomial-free set into the pinned interval [1,N]. -/
theorem transfer {k N : ℕ} (hk : 2 ≤ k) {S : Finset ℕ} (sub : S ⊆ range N)
    (free : Free k 1 S) : S.card ≤ RankinFive.r k N := by
  let T := S.image Nat.succ
  have card : T.card = S.card := card_image_of_injective _ Nat.succ_injective
  rw [← card]
  apply RankinFive.witness_lower hk
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨by omega,mem_range.mp (sub hy)⟩
  · rintro ⟨a,d,hd,ap⟩
    obtain ⟨b,hb,eq⟩ := mem_image.mp (show a∈T by simpa using ap 0 (by omega))
    let P : ℚ[X] := C (b:ℚ) + X*C (d:ℚ)
    have deg : P.natDegree ≤ 1 := by
      apply (natDegree_add_le _ _).trans
      exact max_le (by simp) (((natDegree_mul_le).trans (by simp)))
    have eval (i : Fin k) : P.eval ((i:ℕ):ℚ) = (b + (i:ℕ)*d : ℕ) := by simp [P]
    have vals (i : Fin k) : ∃ x ∈ S, P.eval ((i:ℕ):ℚ) = x := by
      obtain ⟨y,hy,hey⟩ := mem_image.mp (ap i.val i.isLt)
      have h : y = b + i.val*d := by omega
      exact ⟨y,hy,h ▸ eval i⟩
    have h := free P deg vals ⟨0,by omega⟩ ⟨1,by omega⟩
    have eq' := (eval ⟨0,by omega⟩).symm.trans (h.trans (eval ⟨1,by omega⟩))
    have hn : b+0*d = b+1*d := by exact_mod_cast eq'
    omega

private theorem bracket {A : ℕ} (hA : 0<A) (t N : ℕ) :
    ∃ j : ℕ, N ≤ ambient A (j+1) t ∧
      (j:ℝ) ≤ (log (N:ℝ)/log 2)^(1/((t:ℝ)+1)) := by
  classical
  have dominates (i : ℕ) : i^(t+1) ≤ 2*A*i^(t+1) := by
    have h := Nat.mul_le_mul_right (i^(t+1)) (show 1≤2*A by omega)
    simpa using h
  have someM : ∃ j : ℕ, N≤ambient A (j+1) t := by
    refine ⟨N,?_⟩
    exact (Nat.le_succ N).trans ((le_self_pow (show 1≤N+1 by omega) (Nat.succ_ne_zero t)).trans
      ((dominates (N+1)).trans (Nat.lt_pow_self (by decide : 1<2)).le))
  let j := Nat.find someM
  refine ⟨j,Nat.find_spec someM,?_⟩
  by_cases hj : j=0
  · rw [hj,Nat.cast_zero]
    exact rpow_nonneg (div_nonneg (log_natCast_nonneg _) (log_pos (by norm_num)).le) _
  have prev : ambient A j t < N := by
    have h := Nat.find_min someM (m := j-1) (by change j-1<j; omega)
    simpa [show j-1+1=j by omega] using lt_of_not_ge h
  have small : 2^(j^(t+1)) ≤ N :=
    (Nat.pow_le_pow_right (by decide : 0<2) (dominates j)).trans prev.le
  have realSmall : (2:ℝ)^(j^(t+1)) ≤ N := by exact_mod_cast small
  have logs := log_le_log (by positivity : (0:ℝ)<2^(j^(t+1))) realSmall
  rw [log_pow] at logs
  push_cast at logs
  have ratio := (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr logs
  have root := rpow_le_rpow (by positivity : (0:ℝ)≤(j:ℝ)^(t+1)) ratio
    (by positivity : (0:ℝ)≤1/((t:ℝ)+1))
  have cancel : ((t+1:ℕ):ℝ) * (1/((t:ℝ)+1)) = 1 := by push_cast; field_simp
  rwa [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _),cancel,rpow_one] at root

/-- Classical Rankin exponent at every interval length, in the formal
conjectures definition of the maximum cardinality of an AP-free subset. -/
theorem all_lengths {k t : ℕ} (hk : 2^t < k) :
    ∃ C : ℕ, 0<C ∧ ∀ N : ℕ, 0<N →
      (N:ℝ) ≤ (RankinFive.r k N:ℝ) * (2:ℝ)^(C+1) *
        exp (((C:ℝ)*log 2) * (log (N:ℝ)/log 2)^(1/((t:ℝ)+1))) := by
  obtain ⟨A,C,hA,hC,seq⟩ := finite_hierarchy k 1 t (by simpa using hk)
  refine ⟨C,hC,?_⟩
  intro N hN
  obtain ⟨j,order,lim⟩ := bracket hA t N
  obtain ⟨S,sub,free,bound⟩ := seq (j+1) (Nat.succ_pos _)
  have k2 : 2≤k := by have := Nat.one_le_pow t 2 (by decide); omega
  have short := RankinFive.pass_to_shorter hN order
    (bound.trans (Nat.mul_le_mul_right _ (transfer k2 sub free)))
  have b : (N:ℝ) ≤ 2*(RankinFive.r k N:ℝ)*(2:ℝ)^(C*(j+1)) := by exact_mod_cast short
  have eq : (2:ℝ)^(C*(j+1)) = (2:ℝ)^C * exp (((C:ℝ)*log 2)*(j:ℝ)) := by
    rw [show C*(j+1)=C+C*j by ring,pow_add]
    congr 1
    rw [show ((C:ℝ)*log 2)*(j:ℝ) = ((C*j:ℕ):ℝ)*log 2 by push_cast; ring,
      exp_nat_mul,exp_log (by norm_num)]
  rw [eq] at b
  calc
    _ ≤ (RankinFive.r k N:ℝ)*(2:ℝ)^(C+1)*exp (((C:ℝ)*log 2)*(j:ℝ)) :=
      b.trans_eq (by rw [pow_succ]; ring)
    _ ≤ _ := by gcongr

#print axioms transfer
#print axioms all_lengths
end RankinBounds
