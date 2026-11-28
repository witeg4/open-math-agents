import Erdos142Digits
import Mathlib.Tactic

namespace ProgressionCritical
open ProgressionDigits Real Filter
open scoped Topology

/-- Multiplicative digit retention, at the actual prime below the requested
progression length. All logarithms are natural. -/
theorem prime_bound {k p N : ℕ} (hp : p.Prime) (pk : p≤k) (hN : 0<N) :
    exp (-((log (N:ℝ)/log (p:ℝ)+1)/((p:ℝ)-1))) ≤ (r k N:ℝ)/N := by
  let m := Nat.log p N + 1
  have pp : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have pp0 : (0:ℝ)<p := zero_lt_one.trans pp
  have pn : 0<(p:ℝ)-1 := by linarith
  have np : (0:ℝ)<N := by exact_mod_cast hN
  have lp : 0<log (p:ℝ) := log_pos pp
  have num := (prime_density hp pk (Nat.lt_pow_succ_log_self hp.one_lt N).le).1
  have cast : (N:ℝ)*((p:ℝ)-1)^m ≤ (r k N:ℝ)*(p:ℝ)^m := by
    have h : (N:ℝ)*((p-1:ℕ):ℝ)^m ≤ (r k N:ℝ)*(p:ℝ)^m := by exact_mod_cast num
    simpa only [Nat.cast_sub hp.one_lt.le,Nat.cast_one] using h
  have retained : (((p:ℝ)-1)/p)^m ≤ (r k N:ℝ)/N := by
    rw [div_pow,div_le_div_iff₀ (pow_pos pp0 _) np]
    linarith
  have logbound := log_le_sub_one_of_pos (div_pos pp0 pn)
  rw [log_div pp0.ne' pn.ne'] at logbound
  have rat : (p:ℝ)/((p:ℝ)-1)-1=1/((p:ℝ)-1) := by field_simp; ring
  rw [rat] at logbound
  have lower_log : -(1/((p:ℝ)-1)) ≤ log (((p:ℝ)-1)/p) := by
    rw [log_div pn.ne' pp0.ne']; linarith
  have mBound : (m:ℝ) ≤ log (N:ℝ)/log (p:ℝ)+1 := by
    have v : (p:ℝ)^(Nat.log p N) ≤ (N:ℝ) := by exact_mod_cast Nat.pow_log_le_self p hN.ne'
    have ln := log_le_log (pow_pos pp0 _) v
    rw [log_pow] at ln
    dsimp [m]; push_cast
    linarith [(le_div_iff₀ lp).mpr ln]
  apply le_trans _ retained
  rw [← exp_log (pow_pos (div_pos pn pp0) m),log_pow,exp_le_exp]
  have h := mul_le_mul_of_nonneg_left lower_log (Nat.cast_nonneg m : (0:ℝ)≤m)
  have h' := div_le_div_of_nonneg_right mBound pn.le
  linarith [show (m:ℝ)* -(1/((p:ℝ)-1)) = -(m/((p:ℝ)-1)) by ring]

/-- Bertrand's postulate gives a version for every k, including composite k. -/
theorem integer_bound {k N : ℕ} (hk : 4≤k) (hN : 0<N) :
    exp (-((log (N:ℝ)/log ((k:ℝ)/2)+1)/((k:ℝ)/2-1))) ≤ (r k N:ℝ)/N := by
  obtain ⟨p,hp,half,up⟩ := Nat.exists_prime_lt_and_le_two_mul (k/2) (by omega)
  have pk : p≤k := by omega
  have two : (k:ℝ)≤2*(p:ℝ) := by exact_mod_cast (show k≤2*p by omega)
  have large : (4:ℝ)≤k := by exact_mod_cast hk
  have lower : 1<(k:ℝ)/2 := by linarith
  have pbig : (k:ℝ)/2≤p := by linarith
  have lp := log_pos lower
  have lelog := log_le_log (zero_lt_one.trans lower) pbig
  apply le_trans _ (prime_bound hp pk hN)
  apply exp_le_exp.mpr
  apply neg_le_neg
  apply div_le_div₀
  · positivity
  · linarith [div_le_div_of_nonneg_left (log_natCast_nonneg N) lp lelog]
  · linarith
  · linarith

/-- Scaling calculation for a continuously varying base k/d. -/
private theorem penalty_limit {ι : Type*} {l : Filter ι} {k N : ι → ℕ}
    {d rate : ℝ} (hd : 0<d) (hk : Tendsto k l atTop)
    (scale : Tendsto (fun i ↦ log (N i : ℝ)/((k i : ℝ)*log (k i:ℝ))) l (𝓝 rate)) :
    Tendsto (fun i ↦ (log (N i : ℝ)/log ((k i:ℝ)/d)+1)/((k i:ℝ)/d-1)) l (𝓝 (d*rate)) := by
  let x (i : ι) : ℝ := k i
  have grow : Tendsto x l atTop := tendsto_natCast_atTop_atTop.comp hk
  have loggrow := tendsto_log_atTop.comp grow
  have inv : Tendsto (fun i ↦ (x i)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp grow
  have invlog : Tendsto (fun i ↦ (log (x i))⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp loggrow
  have first : Tendsto (fun i ↦ 1-log d*(log (x i))⁻¹) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (invlog.const_mul (log d))
  have second : Tendsto (fun i ↦ 1-d*(x i)⁻¹) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (inv.const_mul d)
  have lim := (((scale.div first one_ne_zero).add inv).mul
    ((tendsto_const_nhds (x := d)).div second one_ne_zero))
  have hlim : Tendsto (fun i ↦ (log (N i:ℝ)/((x i)*log (x i))/(1-log d*(log (x i))⁻¹)
      + (x i)⁻¹)*(d/(1-d*(x i)⁻¹))) l (𝓝 (d*rate)) := by
    simpa [x,mul_comm d rate] using lim
  apply hlim.congr'
  filter_upwards [grow.eventually (eventually_gt_atTop (max 1 d))] with i hi
  have h1 : 1<x i := (le_max_left ..).trans_lt hi
  have h2 : d<x i := (le_max_right ..).trans_lt hi
  have xpos := zero_lt_one.trans h1
  have lp := log_pos h1
  have diff : 0<log (x i)-log d := sub_pos.mpr (log_lt_log hd h2)
  change _ = (log (N i : ℝ)/log (x i/d)+1)/(x i/d-1)
  rw [log_div xpos.ne' hd.ne']
  field_simp

/-- Every fixed density strictly below exp(-2rate) is eventually attainable
when log N/(k log k) tends to rate. -/
theorem critical_all {ι : Type*} {l : Filter ι} {k N : ι → ℕ} {rate : ℝ}
    (hk : Tendsto k l atTop) (hN : ∀ᶠ i in l, 0<N i)
    (scale : Tendsto (fun i ↦ log (N i : ℝ)/((k i : ℝ)*log (k i:ℝ))) l (𝓝 rate)) :
    ∀ δ < exp (-(2*rate)), ∀ᶠ i in l, δ < (r (k i) (N i):ℝ)/N i := by
  intro δ hδ
  have lim := Real.continuous_exp.continuousAt.tendsto.comp (penalty_limit (d := 2) (by norm_num) hk scale).neg
  filter_upwards [lim.eventually (lt_mem_nhds hδ),hk.eventually (eventually_ge_atTop 4),hN]
    with i h ki ni
  exact h.trans_le (integer_bound ki ni)

/-- For prime progression lengths the same construction gives exp(-rate). -/
theorem critical_primes {ι : Type*} {l : Filter ι} {k N : ι → ℕ} {rate : ℝ}
    (hk : Tendsto k l atTop) (hp : ∀ᶠ i in l, (k i).Prime) (hN : ∀ᶠ i in l, 0<N i)
    (scale : Tendsto (fun i ↦ log (N i : ℝ)/((k i : ℝ)*log (k i:ℝ))) l (𝓝 rate)) :
    ∀ δ < exp (-rate), ∀ᶠ i in l, δ < (r (k i) (N i):ℝ)/N i := by
  intro δ hδ
  have lim := Real.continuous_exp.continuousAt.tendsto.comp (penalty_limit (d := 1) (by norm_num) hk scale).neg
  simp only [div_one,one_mul] at lim
  filter_upwards [lim.eventually (lt_mem_nhds hδ),hp,hN] with i h pi ni
  exact h.trans_le (prime_bound pi le_rfl ni)

#print axioms critical_all
#print axioms critical_primes

#print axioms prime_bound
#print axioms integer_bound
end ProgressionCritical
