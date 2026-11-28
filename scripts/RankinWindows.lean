import RankinBounds
import Erdos142Product

/-! Translated logarithmic scale windows. The deficiency and shortfall
definitions use the extremal function from the pinned formal conjecture.
The telescoping identity extends the initial-segment argument in
sturdy4days's TypicalScales.lean, commit 72a392c3335978467df877866cb11f82674adba6. -/
namespace RankinWindows
open Finset Real Filter RankinFive
open scoped Topology

noncomputable def deficiency (k q j : ℕ) : ℝ := j*log q - log (r k (q^j))
noncomputable def loss (k q j h : ℕ) : ℝ := 1-(r k (q^(j+h)):ℝ)/((q:ℝ)^h*r k (q^j))

private lemma positive {k N : ℕ} (hk : 3≤k) (hn : 0<N) : (0:ℝ)<r k N := by
  obtain ⟨C,_,lower⟩ := RankinBounds.all_lengths (k := k) (t := 0) (by simp; omega)
  by_contra! h
  have z : (r k N : ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
  have l := lower N hn
  rw [z,zero_mul,zero_mul] at l
  exact (not_le_of_gt (show (0:ℝ)<N by exact_mod_cast hn)) l

/-- The key inequality shifts the starting scale without changing the error. -/
theorem increment {k q : ℕ} (hk : 3≤k) (hq : 2≤q) (s m : ℕ) :
    deficiency k q (s+(m+1))-deficiency k q s ≤ log q + deficiency k q m := by
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have card := ProgressionProduct.product_lower hk (q^m) (q^s)
  have scales : (2*q^m-1)*q^s ≤ q^(s+(m+1)) := by
    have h := Nat.mul_le_mul_right (q^s) ((Nat.sub_le (2*q^m) 1).trans (Nat.mul_le_mul_right (q^m) hq))
    exact h.trans_eq (by rw [pow_add,pow_succ]; ring)
  have grow := card.trans (RankinFive.maxCard_monotone k scales)
  have fp (j : ℕ) : (0:ℝ)<r k (q^j) := positive hk (pow_pos (by omega) _)
  have realGrow : (r k (q^m):ℝ)*r k (q^s) ≤ r k (q^(s+(m+1))) := by exact_mod_cast grow
  have ln := log_le_log (mul_pos (fp m) (fp s)) realGrow
  rw [log_mul (fp m).ne' (fp s).ne'] at ln
  unfold deficiency; push_cast; linarith

theorem window_bound {k q t : ℕ} (hk : 3≤k) (ht : 2^t<k) (hq : 2≤q) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ s m : ℕ,
      deficiency k q (s+m)-deficiency k q s ≤ A+B*(m:ℝ)^(1/((t:ℝ)+1)) := by
  obtain ⟨C,_,lower⟩ := RankinBounds.all_lengths ht
  let a : ℝ := 1/((t:ℝ)+1)
  have ap : 0<a := by dsimp [a]; positivity
  have qp : 1<(q:ℝ) := by exact_mod_cast (show 1<q by omega)
  have lq := log_pos qp
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  let A : ℝ := log q + ((C:ℝ)+1)*log 2
  let B : ℝ := ((C:ℝ)*log 2)*(log q/log 2)^a
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨A,B,hA,hB,?_⟩
  intro s m
  cases m with
  | zero =>
    simp only [Nat.add_zero, sub_self, Nat.cast_zero]
    positivity
  | succ m =>
    have size := lower (q^m) (pow_pos (by omega) _)
    have pos := positive hk (N := q^m) (pow_pos (by omega) _)
    push_cast at size
    have logs := log_le_log (pow_pos (zero_lt_one.trans qp) m) size
    rw [log_mul (mul_pos pos (pow_pos (by norm_num) _)).ne' (exp_ne_zero _),
      log_mul pos.ne' (pow_ne_zero _ (by norm_num)),log_exp,log_pow,log_pow] at logs
    push_cast at logs
    have split : (((m:ℝ)*log q)/log 2)^a = (m:ℝ)^a*(log q/log 2)^a := by
      rw [mul_div_assoc,mul_rpow (Nat.cast_nonneg _) (div_nonneg lq.le l2.le)]
    have diff : deficiency k q m ≤ ((C:ℝ)+1)*log 2 + B*(m:ℝ)^a := by
      change _ ≤ _ + _ * (((m:ℝ)*log q)/log 2)^a at logs
      rw [split] at logs
      dsimp [deficiency,B]
      linarith only [logs]
    have monot : (m:ℝ)^a ≤ ((m+1:ℕ):ℝ)^a :=
      rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast m.le_succ) ap.le
    have base := increment hk hq s m
    change _ ≤ A+B*((m+1:ℕ):ℝ)^a
    dsimp [A]
    linarith only [base,diff,mul_le_mul_of_nonneg_left monot hB]

lemma shortfall {k q : ℕ} (hk : 3≤k) (hq : 2≤q) (s h : ℕ) :
    0 ≤ loss k q s h ∧ loss k q s h ≤ deficiency k q (s+h)-deficiency k q s := by
  have qpos : 0<q := by omega
  have qp : (0:ℝ)<q := by exact_mod_cast qpos
  have fp (j : ℕ) := positive hk (N := q^j) (pow_pos qpos _)
  have den := mul_pos (pow_pos qp h) (fp s)
  have bound : r k (q^(s+h)) ≤ q^h*r k (q^s) := by
    rw [Nat.add_comm,pow_add]; exact RankinFive.tiles k _ _
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_one den).mpr
    exact_mod_cast bound
  · have l := log_le_sub_one_of_pos (div_pos (fp (s+h)) den)
    rw [log_div (fp _).ne' den.ne',log_mul (pow_ne_zero _ qp.ne') (fp _).ne',log_pow] at l
    unfold loss deficiency; push_cast; linarith

theorem total_shortfall {k q t : ℕ} (hk : 3≤k) (ht : 2^t<k) (hq : 2≤q) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ s m h : ℕ,
      ∑ j ∈ range m, loss k q (s+j) h ≤ h*(A+B*(m:ℝ)^(1/((t:ℝ)+1))) := by
  obtain ⟨A,B,hA,hB,win⟩ := window_bound hk ht hq
  refine ⟨A,B,hA,hB,?_⟩
  intro s m h
  let d (j : ℕ) := deficiency k q (s+j)
  have sh := sum_range_add d h m
  have sm := sum_range_add d m h
  rw [Nat.add_comm h m] at sh
  calc
    _ ≤ ∑ j ∈ range m, (d (j+h)-d j) := by
      apply sum_le_sum
      intro j _
      simpa only [d,Nat.add_assoc] using (shortfall hk hq (s+j) h).2
    _ = ∑ i ∈ range h, (d (m+i)-d i) := by
      simp only [sum_sub_distrib]
      simp_rw [Nat.add_comm _ h]
      linarith
    _ ≤ ∑ _i ∈ range h, (A+B*(m:ℝ)^(1/((t:ℝ)+1))) := by
      apply sum_le_sum
      intro i _
      simpa [d,Nat.add_assoc,Nat.add_comm m i] using win (s+i) m
    _ = _ := by simp [mul_add]

open Classical in
noncomputable def exceptions (k q s m h : ℕ) (δ : ℝ) : Finset ℕ :=
  (range m).filter fun j ↦ δ ≤ loss k q (s+j) h

/-- Count exceptional exponents in a window of any position and length. -/
theorem exceptional_count {k q t : ℕ} (hk : 3≤k) (ht : 2^t<k) (hq : 2≤q) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ (s m h : ℕ) (δ : ℝ),
      δ*(exceptions k q s m h δ).card ≤ h*(A+B*(m:ℝ)^(1/((t:ℝ)+1))) := by
  classical
  obtain ⟨A,B,pa,pb,total⟩ := total_shortfall hk ht hq
  refine ⟨A,B,pa,pb,?_⟩
  intro s m h δ
  let T := exceptions k q s m h δ
  calc
    _ = ∑ _i ∈ T, δ := by simp [T,mul_comm]
    _ ≤ ∑ j ∈ T, loss k q (s+j) h := sum_le_sum fun j hj ↦ (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ range m, loss k q (s+j) h :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun j _ _ ↦ (shortfall hk hq (s+j) h).1
    _ ≤ _ := total s m h

/-- Density zero in translated windows, allowing arbitrary starts s(m). -/
theorem uniform_density_zero {k q : ℕ} (hk : 3≤k) (hq : 2≤q) (s : ℕ → ℕ)
    (h : ℕ) {δ : ℝ} (hd : 0<δ) :
    Tendsto (fun m : ℕ ↦ ((exceptions k q (s m) m h δ).card:ℝ)/m) atTop (𝓝 0) := by
  obtain ⟨A,B,pa,pb,bound⟩ := exceptional_count (t := 1) hk (by simp; omega) hq
  have inv : Tendsto (fun m : ℕ ↦ (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have power : Tendsto (fun m : ℕ ↦ (m:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  have limit : Tendsto (fun m : ℕ ↦ ((h:ℝ)/δ)*(A*(m:ℝ)⁻¹+B*(m:ℝ)^(-(1/2:ℝ)))) atTop (𝓝 0) := by
    simpa using ((inv.const_mul A).add (power.const_mul B)).const_mul ((h:ℝ)/δ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
  · exact Eventually.of_forall fun m ↦ by positivity
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have mp : (0:ℝ)<m := by exact_mod_cast hm
    have b := bound (s m) m h δ
    norm_num at b
    apply (div_le_iff₀ mp).mpr
    have cancel : (m:ℝ)^(-(1/2:ℝ))*(m:ℝ) = (m:ℝ)^(1/2:ℝ) := by
      nth_rw 2 [← rpow_one (m:ℝ)]
      rw [← rpow_add mp]; norm_num
    have eq : (h/δ)*(A*(m:ℝ)⁻¹+B*(m:ℝ)^(-(1/2:ℝ)))*(m:ℝ) =
        (h:ℝ)*(A+B*(m:ℝ)^(1/2:ℝ))/δ := by
      rw [mul_assoc,add_mul,mul_assoc A,mul_assoc B,inv_mul_cancel₀ mp.ne',mul_one,cancel]
      ring
    rw [eq]
    apply (le_div_iff₀ hd).mpr
    nlinarith only [b]

#print axioms exceptional_count
#print axioms uniform_density_zero

#print axioms total_shortfall
end RankinWindows
