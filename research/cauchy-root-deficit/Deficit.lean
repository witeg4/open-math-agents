import Mathlib

open scoped InnerProductSpace ComplexConjugate BigOperators
open MeasureTheory Finset Filter

namespace CauchyRootDeficit

/-- A fixed comparison vector converts the triangle deficit into a quadratic
error. Uniformly small deviations therefore give second-order cancellation. -/
theorem quadratic_deficit {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (v : ι → E) (b : E) :
    2*‖b‖*((∑ i, ‖v i‖)-‖∑ i,v i‖) ≤ ∑ i, ‖v i-b‖^2 := by
  have one (i : ι) : 2*‖b‖*‖v i‖ - 2*inner ℝ (v i) b ≤ ‖v i-b‖^2 := by
    rw [norm_sub_sq_real]
    nlinarith [sq_nonneg (‖v i‖-‖b‖)]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner] at sum
  linarith [real_inner_le_norm (∑ i,v i) b]

noncomputable def defect {ι : Type*} [Fintype ι] (a : ι → ℂ) (z : ℂ) : ℝ :=
  (∑ i, ‖1 / (z-a i)‖) - ‖∑ i, 1 / (z-a i)‖

theorem defect_nonneg {ι : Type*} [Fintype ι] (a : ι → ℂ) (z : ℂ) :
    0 ≤ defect a z := sub_nonneg.mpr (norm_sum_le ..)

/-- Outside twice the pole radius the decay is cubic in distance. -/
theorem cubic_tail {ι : Type*} [Fintype ι] (a : ι → ℂ) (z : ℂ) (hz : 0 < ‖z‖)
    (far : ∀ i, 2*‖a i‖ ≤ ‖z‖) :
    defect a z ≤ 2*(∑ i, ‖a i‖^2)/‖z‖^3 := by
  have zn := norm_pos_iff.mp hz
  have sep (i : ι) : ‖z‖/2 ≤ ‖z-a i‖ := by
    have := norm_sub_norm_le z (a i)
    linarith [far i]
  have each (i : ι) : ‖1/(z-a i)-1/z‖ ≤ 2*‖a i‖/‖z‖^2 := by
    have pos : 0 < ‖z-a i‖ := by linarith [sep i]
    have eqn : 1/(z-a i)-1/z = a i/((z-a i)*z) := by
      field_simp [zn,norm_pos_iff.mp pos]
      ring
    rw [eqn, norm_div, norm_mul]
    apply (div_le_div_iff₀ (mul_pos pos hz) (sq_pos_of_pos hz)).mpr
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (a i)) hz.le)
      (show 0 ≤ 2*‖z-a i‖-‖z‖ by linarith [sep i])]
  have squares := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (each i) 2)
  have scalar (i : ι) : (2*‖a i‖/‖z‖^2)^2 = (4/‖z‖^4)*‖a i‖^2 := by ring
  simp_rw [scalar] at squares
  rw [← Finset.mul_sum] at squares
  have q := (quadratic_deficit (fun i => 1/(z-a i)) (1/z)).trans squares
  change 2*‖1/z‖*(defect a z) ≤ _ at q
  rw [norm_div, norm_one] at q
  field_simp [hz.ne'] at q ⊢
  nlinarith only [q, hz, pow_pos hz 3]

theorem local_kernel (a : ℂ) : LocallyIntegrable (fun z : ℂ => ‖1/(z-a)‖) volume := by
  have base : LocallyIntegrable (fun z : ℂ => ‖1/z‖) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C:=1) (α:=1)
      (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex]) ?_ ?_
    · filter_upwards with z
      simp [Real.rpow_neg (norm_nonneg _)]
    · fun_prop
  rw [locallyIntegrable_iff]
  intro K hK
  let e := Homeomorph.addRight (-a)
  have pres := measurePreserving_add_right (volume : Measure ℂ) (-a)
  have img := base.integrableOn_isCompact (hK.image e.continuous)
  simpa [e, Function.comp_def, sub_eq_add_neg] using
    (pres.integrableOn_image e.toMeasurableEquiv.measurableEmbedding).mp img

theorem finite_defect {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    Integrable (defect a) volume := by
  classical
  let M : ℝ := 1+2*∑ i, ‖a i‖
  let T : ℝ := ∑ i, ‖a i‖^2
  have Tnn : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let K := Metric.closedBall (0:ℂ) M
  have meas : Measurable (defect a) := by unfold defect; fun_prop
  have localPart : IntegrableOn (defect a) K := by
    have major : IntegrableOn (fun z : ℂ => ∑ i, ‖1/(z-a i)‖) K :=
      integrable_finsetSum _ (fun i _ => (local_kernel (a i)).integrableOn_isCompact
        (isCompact_closedBall _ _))
    apply major.mono' meas.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (defect_nonneg ..)]
    exact sub_le_self _ (norm_nonneg _)
  have farPart : IntegrableOn (defect a) Kᶜ := by
    have major := integrable_one_add_norm (μ := (volume : Measure ℂ)) (r:=3)
      (by norm_num [Complex.finrank_real_complex])
    apply (major.const_mul (16*T)).integrableOn.mono' meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet.compl :
      MeasurableSet Kᶜ)] with z hz
    have out : M < ‖z‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hz
    have small : ∀ i, ‖a i‖ ≤ ∑ j, ‖a j‖ := fun i =>
      Finset.single_le_sum (f:=fun j => ‖a j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    have one : 1 ≤ ‖z‖ := by
      dsimp [M] at out
      linarith [Finset.sum_nonneg (s:=Finset.univ) (fun j _ => norm_nonneg (a j))]
    have pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one one
    have h := cubic_tail a z pos (fun i => by dsimp [M] at out; linarith [small i])
    rw [Real.norm_eq_abs, abs_of_nonneg (defect_nonneg ..)]
    apply h.trans
    change 2*T/‖z‖^3 ≤ 16*T * (1+‖z‖)^(-(3:ℝ))
    rw [Real.rpow_neg (by positivity), show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have c := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖z‖) (show 1+‖z‖ ≤ 2*‖z‖ by linarith) 3
    nlinarith [mul_le_mul_of_nonneg_left c Tnn]
  simpa using localPart.union farPart

/-- The finiteness conjunct of the assigned H1, for an arbitrary finite root family. -/
theorem registered_finiteness {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (defect a z) < ⊤ := by
  exact ENNReal.mul_lt_top (by simp [Real.pi_pos]) (finite_defect a).lintegral_lt_top

end CauchyRootDeficit
