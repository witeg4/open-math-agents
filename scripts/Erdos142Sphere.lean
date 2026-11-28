import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic

/-!
# Testing stretched-exponential bounds using Behrend spheres

The finite lower estimate is Mathlib's Behrend.bound_aux' at explicit parameters.
The convention-conversion lemma is from the project's merged R2.H1.R1 reduction.
-/
namespace ProgressionSphere
open Finset

def Free (S : Finset ℕ) (k : ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S

lemma free_of_noAP {V : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ V) :
    (V : Set ℕ).IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  intro T hsub hT
  obtain ⟨a, d, hcard, hterms⟩ := hT
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    rw [hs] at hcard
    exact hk'.ne (by simpa using hcard)
  exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim


noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

theorem witness_lower {k N : ℕ} (hk : 2≤k) {S : Finset ℕ} (hs : S ⊆ Icc 1 N)
    (hf : Free S k) : S.card ≤ r k N := by
  apply le_csSup
  · refine ⟨N,?_⟩
    rintro _ ⟨T, ht, _, rfl⟩
    exact (card_le_card ht).trans_eq (Nat.card_Icc _ _)
  · exact ⟨S,hs,free_of_noAP hk hf,rfl⟩



open Real Filter
open scoped Topology

lemma roth_le {k : ℕ} (hk : 3≤k) (N : ℕ) : rothNumberNat N ≤ r k N := by
  obtain ⟨S,sub,card,free⟩ := rothNumberNat_spec N
  let T := S.image (fun x ↦ x+1)
  have contained : T ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (sub hy)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have good : Free T k := by
    rintro ⟨a,d,hd,prog⟩
    obtain ⟨x,hx,ex⟩ := mem_image.mp (prog 0 (by omega))
    obtain ⟨y,hy,ey⟩ := mem_image.mp (prog 1 (by omega))
    obtain ⟨z,hz,ez⟩ := mem_image.mp (prog 2 (by omega))
    change x+1=a+0*d at ex
    change y+1=a+1*d at ey
    change z+1=a+2*d at ez
    have eq := threeAPFree_iff_eq_right.mp free hx hy hz (by omega)
    omega
  have size : T.card=S.card := card_image_of_injective _ (fun x y h ↦ Nat.add_right_cancel h)
  simpa only [← card,← size] using witness_lower (by omega : 2≤k) contained good

def scale (m : ℕ) := (2*2^m)^(2*m)

lemma scale_eq (m : ℕ) : scale m=2^(2*m*(m+1)) := by
  simp only [scale,← pow_succ',← pow_mul]
  congr 1
  ring

lemma sphere_bound {k m : ℕ} (hk : 3≤k) (hm : 0<m) :
    (scale m : ℝ) ≤ (r k (scale m) : ℝ)*(2*m)*(2:ℝ)^(4*m) := by
  let d := 2^m
  have small : (2*d-1)^(2*m) ≤ scale m := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have nb := (rothNumberNat.monotone small).trans (roth_le hk _)
  have nbR : (rothNumberNat ((2*d-1)^(2*m)) : ℝ) ≤ (r k (scale m) : ℝ) := by exact_mod_cast nb
  have z := (Behrend.bound_aux' (2*m) d).trans nbR
  have pos : 0 < ((2*m*d^2 : ℕ) : ℝ) := by dsimp [d]; positivity
  have g := (div_le_iff₀ pos).mp z
  push_cast at g
  have eqN : (scale m : ℝ) = (2:ℝ)^(2*m)*(d:ℝ)^(2*m) := by simp [scale,d,mul_pow]
  rw [eqN]
  calc
    _ ≤ (2:ℝ)^(2*m)*((r k (scale m) : ℝ)*((2*m)*(d:ℝ)^2)) := by gcongr
    _ = _ := by
      simp only [d,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
      rw [show 4*m=2*m+m*2 by omega,pow_add]
      ring

lemma root_lower (m : ℕ) : (m : ℝ)*√(2*log 2) ≤ √(log (scale m : ℝ)) := by
  rw [scale_eq,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  push_cast
  have ln := log_pos (by norm_num : (1:ℝ)<2)
  have sq := Real.sq_sqrt (by positivity : (0:ℝ)≤2*log 2)
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  nlinarith only [sq, mul_nonneg (Nat.cast_nonneg m : (0:ℝ)≤m) ln.le,
    congrArg (fun x : ℝ ↦ (m:ℝ)^2*x) sq]

lemma scale_tends : Tendsto scale atTop atTop := by
  apply tendsto_atTop_mono (fun m ↦ ?_) tendsto_id
  rw [scale_eq]
  exact (show m ≤ 2*m*(m+1) by nlinarith).trans (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<2)))

/-- Every eventual stretched-exponential upper bound at exponent 1/2
must accommodate the optimized classical sphere subsequence. -/
theorem endpoint {k : ℕ} (hk : 3≤k) {C c : ℝ} (hC : 0<C) (hc : 0<c)
    (upper : ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ C*N*exp (-c*√(log (N:ℝ)))) :
    c ≤ 2*√(2*log 2) := by
  by_contra! contrary
  let D := c*√(2*log 2)-4*log 2
  have logpos := log_pos (by norm_num : (1:ℝ)<2)
  have sq := sq_sqrt (by positivity : (0:ℝ)≤2*log 2)
  have rootpos : 0<√(2*log 2) := by positivity
  have hp : 0<D := by
    dsimp [D]
    nlinarith only [mul_lt_mul_of_pos_right contrary rootpos,sq]
  obtain ⟨M,hM⟩ := eventually_atTop.mp (scale_tends.eventually upper)
  obtain ⟨s,hs⟩ := exists_nat_gt (4*C/D^2)
  let m := max (max M s) 1
  have hm : 0<m := by dsimp [m]; omega
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have large : 4*C < D^2*(m:ℝ) := by
    have l : (s:ℝ)≤m := by exact_mod_cast (show s≤m by dsimp [m]; omega)
    have := (div_lt_iff₀ (sq_pos_of_pos hp)).mp (hs.trans_le l)
    linarith
  have upperN := hM m (by dsimp [m]; omega)
  have sphere := sphere_bound hk hm
  have Npos : (0:ℝ)<scale m := by dsimp [scale]; positivity
  have power : (2:ℝ)^(4*m)=exp ((4*m:ℕ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  rw [power] at sphere
  have root := root_lower m
  have shrink := exp_le_exp.mpr (mul_le_mul_of_nonpos_left root (neg_nonpos.mpr hc.le))
  have up : (r k (scale m) : ℝ) ≤ C*scale m*exp (-c*((m:ℝ)*√(2*log 2))) :=
    upperN.trans (mul_le_mul_of_nonneg_left shrink (by positivity))
  have comb := sphere.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right up (by positivity : (0:ℝ)≤2*m)) (exp_nonneg _))
  have rearr : (scale m : ℝ) ≤ scale m * ((2*C*m)*exp (-(D*m))) := by
    refine comb.trans_eq ?_
    push_cast
    rw [show -(D*(m:ℝ))=(-c*((m:ℝ)*√(2*log 2)))+(4*m)*log 2 by dsimp [D]; ring,exp_add]
    ring
  have norm := (le_mul_iff_one_le_right Npos).mp rearr
  rw [exp_neg,← div_eq_mul_inv] at norm
  have expUp := (one_le_div (exp_pos _)).mp norm
  have growth := quadratic_le_exp_of_nonneg (mul_nonneg hp.le hmR.le)
  nlinarith only [growth,expUp,mul_lt_mul_of_pos_right large hmR,mul_nonneg hp.le hmR.le]


/-- The exponent in any fixed-length upper estimate has to be at most 1/2. -/
theorem power_limit {k : ℕ} (hk : 3≤k) {C c ε : ℝ} (hC : 0<C) (hc : 0<c)
    (upper : ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ C*N*exp (-c*(log (N:ℝ))^ε)) :
    ε ≤ 1/2 := by
  by_contra! he
  let B := 2*√(2*log 2)+1
  have Bpos : 0<B := by dsimp [B]; positivity
  have grow : Tendsto (fun N : ℕ ↦ (log (N:ℝ))^(ε-1/2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0<ε-1/2)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have bound : ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ C*N*exp (-B*√(log (N:ℝ))) := by
    filter_upwards [upper,grow.eventually (eventually_ge_atTop (B/c)),eventually_gt_atTop 1] with N h hlarge hN
    have ln : 0<log (N:ℝ) := log_pos (by exact_mod_cast hN)
    have hB : B ≤ c*(log (N:ℝ))^(ε-1/2) := by
      have v := (div_le_iff₀ hc).mp hlarge
      linarith
    have factor : (log (N:ℝ))^ε=√(log (N:ℝ))*(log (N:ℝ))^(ε-1/2) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add ln]; congr 1; ring
    refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    rw [factor]
    nlinarith only [mul_le_mul_of_nonneg_left hB (sqrt_nonneg (log (N:ℝ)))]
  have impossible := endpoint hk hC Bpos bound
  dsimp [B] at impossible
  linarith

end ProgressionSphere
#print axioms ProgressionSphere.endpoint

#print axioms ProgressionSphere.power_limit
