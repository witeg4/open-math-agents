import RankinBounds

namespace RankinExponents
open Filter Real RankinFive
open scoped Topology

def Upper (k : ℕ) (C c ε : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ C*N*exp (-c*(log (N:ℝ))^ε)

/-- Restrictions on every admissible upper exponent, including k-dependent
multipliers and an arbitrary (possibly k-dependent) starting threshold. -/
theorem exponent_le {k t : ℕ} (hk : 2^t < k) {C c ε : ℝ}
    (hC : 0<C) (hc : 0<c) (upper : Upper k C c ε) :
    ε ≤ 1/((t:ℝ)+1) := by
  let a : ℝ := 1/((t:ℝ)+1)
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨K,hK,lower⟩ := RankinBounds.all_lengths hk
  let A : ℝ := 2^(K+1)
  let B : ℝ := (K:ℝ)*log 2 / (log 2)^a
  have hA : 0<A := by dsimp [A]; positivity
  have hlog : 0<log 2 := log_pos (by norm_num)
  have hB : 0<B := by dsimp [B]; positivity
  have comparison : ∀ᶠ N : ℕ in atTop,
      c*(log (N:ℝ))^ε ≤ log (C*A)+B*(log (N:ℝ))^a := by
    filter_upwards [upper,eventually_gt_atTop 1] with N up hN
    have ln : 0<log (N:ℝ) := log_pos (by exact_mod_cast hN)
    have lo := lower N (by omega)
    change (N:ℝ) ≤ (r k N:ℝ)*A*exp (((K:ℝ)*log 2)*(log (N:ℝ)/log 2)^a) at lo
    rw [div_rpow ln.le hlog.le] at lo
    have eq : ((K:ℝ)*log 2)*((log (N:ℝ))^a/(log 2)^a) = B*(log (N:ℝ))^a := by
      dsimp [B]; ring
    rw [eq] at lo
    have comb := lo.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up hA.le)
      (exp_nonneg _))
    have rearr : (N:ℝ) ≤ (N:ℝ)*((C*A)*exp (B*(log (N:ℝ))^a-c*(log (N:ℝ))^ε)) := by
      refine comb.trans_eq ?_
      rw [sub_eq_add_neg,exp_add]
      rw [neg_mul]; ring
    have pos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have le := (le_mul_iff_one_le_right pos).mp rearr
    have logs := log_le_log (by norm_num : (0:ℝ)<1) le
    rw [log_one,log_mul (mul_pos hC hA).ne' (exp_ne_zero _),log_exp] at logs
    linarith
  by_contra! he
  change a < ε at he
  have tog : Tendsto (fun N : ℕ ↦ log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have grow := (tendsto_rpow_atTop (sub_pos.mpr he)).comp tog
  have far : ∀ᶠ N : ℕ in atTop, (|log (C*A)|+B)/c < (log (N:ℝ))^(ε-a) :=
    grow.eventually (eventually_gt_atTop _)
  obtain ⟨N,bound,large,one⟩ := (comparison.and (far.and (tog.eventually (eventually_ge_atTop 1)))).exists
  have nonneg : 0≤log (N:ℝ) := zero_le_one.trans one
  have unit : 1≤(log (N:ℝ))^a := one_le_rpow one ha.le
  have pos : 0<(log (N:ℝ))^a := zero_lt_one.trans_le unit
  have scale : log (C*A) ≤ |log (C*A)| *(log (N:ℝ))^a :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) unit)
  have factor : (log (N:ℝ))^ε=(log (N:ℝ))^(ε-a)*(log (N:ℝ))^a := by
    rw [← Real.rpow_add (zero_lt_one.trans_le one)]; congr 1; ring
  rw [factor] at bound
  have excess := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp large) pos
  nlinarith only [bound,scale,excess]

/-- Direct k-indexed form of the staircase exponent bound. -/
theorem exponent_le_log {k : ℕ} (hk : 2 ≤ k) {C c ε : ℝ}
    (hC : 0<C) (hc : 0<c) (upper : Upper k C c ε) :
    ε ≤ 1/((Nat.log 2 (k-1):ℝ)+1) := by
  apply exponent_le (k := k) (t := Nat.log 2 (k-1)) _ hC hc upper
  exact (Nat.pow_log_le_self 2 (by omega : k-1 ≠ 0)).trans_lt (by omega)

/-- For any positive tolerance, all sufficiently large k require a smaller
upper exponent. No uniformity of the other constants is assumed. -/
theorem exponents_vanish (E : ℕ → ℝ)
    (H : ∀ k ≥ 4, ∃ C c : ℝ, 0<C ∧ 0<c ∧ Upper k C c (E k)) :
    ∀ δ : ℝ, 0<δ → ∃ K : ℕ, ∀ k ≥ K, E k < δ := by
  intro δ hδ
  obtain ⟨t,ht⟩ := exists_nat_gt (1/δ)
  refine ⟨max 4 (2^t+1), ?_⟩
  intro k hk
  obtain ⟨C,c,hC,hc,hu⟩ := H k ((le_max_left ..).trans hk)
  have hkt : 2^t<k := (le_max_right ..).trans hk
  apply (exponent_le hkt hC hc hu).trans_lt
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<(t:ℝ)+1)).mpr
  have := (div_lt_iff₀ hδ).mp ht
  nlinarith

theorem exponent_tendsto_zero (E : ℕ → ℝ)
    (positive : ∀ k ≥ 4, 0 ≤ E k)
    (H : ∀ k ≥ 4, ∃ C c : ℝ, 0<C ∧ 0<c ∧ Upper k C c (E k)) :
    Tendsto E atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop 4] with k hk
    exact hb.trans_le (positive k hk)
  · intro b hb
    obtain ⟨K,hK⟩ := exponents_vanish E H b hb
    exact eventually_atTop.mpr ⟨K,hK⟩

theorem no_uniform_exponent :
    ¬ ∃ ε : ℝ, 0<ε ∧ ∀ k ≥ 4, ∃ C c : ℝ, 0<C ∧ 0<c ∧ Upper k C c ε := by
  rintro ⟨ε,hε,H⟩
  obtain ⟨K,small⟩ := exponents_vanish (fun _ ↦ ε) H ε hε
  exact (lt_irrefl ε) (small K le_rfl)

#print axioms exponent_le
#print axioms exponent_le_log
#print axioms exponents_vanish
#print axioms exponent_tendsto_zero
#print axioms no_uniform_exponent
end RankinExponents
