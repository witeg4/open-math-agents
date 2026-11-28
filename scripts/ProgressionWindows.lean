import RothAPWindows

/-! Uniform arithmetic-window discrepancy for near-maximizing progression-free sets. -/
namespace ProgressionWindows
open Finset Filter RankinFive RothScales
open scoped Topology

/-- Affine restriction, including conversion from [0,L) to the extremal
function's convention [1,L]. -/
lemma window_cap {A : Finset ℕ} {k : ℕ} (hk : 2≤k)
    (free : (A:Set ℕ).IsAPOfLengthFree k) (a d L : ℕ) (hd : 0<d) :
    (A∩window a d L).card ≤ r k L := by
  classical
  let T := (range L).filter (fun t ↦ a+t*d ∈ A)
  let U := T.image (fun t ↦ t+1)
  have inj : Function.Injective (fun t : ℕ ↦ a+t*d) := by
    intro i j eq
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel eq)
  have image : T.image (fun t ↦ a+t*d) = A∩window a d L := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp ht).2,mem_image.mpr ⟨t,(mem_filter.mp ht).1,rfl⟩⟩
    · intro hx
      obtain ⟨ha,hw⟩ := mem_inter.mp hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,ha⟩,rfl⟩
  have sub : U ⊆ Icc 1 L := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (mem_filter.mp ht).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have noAP : ProgressionProduct.Free U k := by
    rintro ⟨u,e,he,all⟩
    have start := all 0 (by omega)
    simp only [Nat.zero_mul,Nat.add_zero] at start
    obtain ⟨t,_,et⟩ := mem_image.mp start
    have eu : 1≤u := by change t+1=u at et; omega
    apply ProgressionProduct.no_positive_step hk free
    refine ⟨a+(u-1)*d,e*d,Nat.mul_pos he hd,?_⟩
    intro i hi
    obtain ⟨z,hz,ez⟩ := mem_image.mp (all i hi)
    have mem := (mem_filter.mp hz).2
    change z+1=u+i*e at ez
    have zform : z=u-1+i*e := by omega
    rw [zform] at mem
    change a+(u-1)*d+i*(e*d) ∈ A
    rwa [show a+(u-1)*d+i*(e*d)=a+(u-1+i*e)*d by ring]
  have size : U.card=T.card := card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)
  rw [← image,card_image_of_injective _ inj,← size]
  exact ProgressionProduct.witness_lower hk sub noAP

lemma tiles_real (k b : ℕ) {L : ℕ} (hL : 0<L) :
    (r k b:ℝ) ≤ ((b:ℝ)/L+1)*r k L := by
  have below : b≤(b/L+1)*L := by
    have h := Nat.mod_add_div b L
    have h' := Nat.mod_lt b hL
    rw [Nat.add_mul,one_mul,mul_comm (b/L)]
    omega
  have cap := (maxCard_monotone k below).trans (tiles k L (b/L+1))
  have frac : ((b/L:ℕ):ℝ) ≤ (b:ℝ)/L := by
    apply (le_div_iff₀ (by exact_mod_cast hL)).mpr
    exact_mod_cast Nat.div_mul_le_self b L
  calc
    _ ≤ ((b/L:ℕ)+1:ℝ)*r k L := by exact_mod_cast cap
    _ ≤ _ := by gcongr

private lemma arithmetic {x y Q M τ : ℝ} (hx : 0≤x) (h1 : x≤1)
    (y0 : 0≤y) (yf : y≤τ) (small : τ≤1/4) (Mp : 0≤M)
    (Qp : 0≤Q) (available : (1-τ)*Q≤(1+τ)*M) :
    (x+y)*Q≤(x+5*τ)*M := by
  have tp := y0.trans yf
  have num : (x+τ)*(1+τ)≤(x+5*τ)*(1-τ) := by
    nlinarith only [tp,mul_le_mul_of_nonneg_right h1 tp,mul_le_mul_of_nonneg_right small tp]
  apply le_of_mul_le_mul_left (a:=1-τ) _ (by linarith)
  calc
    (1-τ)*((x+y)*Q) ≤ (1-τ)*((x+τ)*Q) := by gcongr; linarith
    _ = (x+τ)*((1-τ)*Q) := by ring
    _ ≤ (x+τ)*((1+τ)*M) := mul_le_mul_of_nonneg_left available (by linarith)
    _ = ((x+τ)*(1+τ))*M := by ring
    _ ≤ ((x+5*τ)*(1-τ))*M := mul_le_mul_of_nonneg_right num Mp
    _ = _ := by ring

def NearBad (k q j : ℕ) (τ η : ℝ) : Prop :=
  ∃ (A : Finset ℕ) (a d l : ℕ), A⊆range (q^j) ∧ (A:Set ℕ).IsAPOfLengthFree k ∧
    (r k (q^j):ℝ)≤(1+τ)*A.card ∧ 0<d ∧ a+l*d<q^j ∧
    η < |((A∩window a d (l+1)).card:ℝ)/A.card-((l:ℝ)+1)/(q^j:ℕ)|

private lemma rpositive {k N : ℕ} (hk : 3≤k) (hN : 0<N) : (0:ℝ)<r k N := by
  obtain ⟨C,_,lo⟩ := RankinBounds.all_lengths (k:=k) (t:=0) (by simp; omega)
  by_contra! h
  have z := le_antisymm h (Nat.cast_nonneg _)
  have bound := lo N hN
  rw [z,zero_mul,zero_mul] at bound
  exact (not_le_of_gt (show (0:ℝ)<N by exact_mod_cast hN)) bound

theorem near_forces_loss {k q j h D : ℕ} (hk : 3≤k) (hq : 2≤q) (hD : 1≤D)
    {τ η : ℝ} (hp : 0<τ) (small : τ≤1/4) (mesh : 1/(q:ℝ)^h≤τ)
    (large : 2≤(D:ℝ)*η) (budget : ((D:ℝ)+1)*(5*τ)≤η) :
    NearBad k q (j+h) τ η → τ≤RankinWindows.loss k q j h := by
  rintro ⟨A,a,d,l,hA,free,near,hd,fit,fail⟩
  by_contra! low
  let N := q^(j+h)
  let L := q^j
  let H := (q:ℝ)^h
  have qpos : 0<q := by omega
  have qp : (0:ℝ)<q := by exact_mod_cast qpos
  have Np : 0<N := pow_pos qpos _
  have Lp : 0<L := pow_pos qpos _
  have hpH : 0<H := pow_pos qp _
  have nr : (0:ℝ)<N := by exact_mod_cast Np
  have lr : (0:ℝ)<L := by exact_mod_cast Lp
  have eqN : (N:ℝ)=H*L := by dsimp [N,H,L]; push_cast; rw [pow_add,mul_comm]
  have rN := rpositive hk Np
  have rL := rpositive hk Lp
  change (r k N:ℝ)≤(1+τ)*A.card at near
  have rA : (0:ℝ)<A.card := by
    by_contra! z
    nlinarith only [rN,near,mul_nonpos_of_nonneg_of_nonpos (show 0≤1+τ by linarith) z]
  change 1-(r k N:ℝ)/(H*r k L)<τ at low
  have available : (1-τ)*(H*r k L)≤(1+τ)*A.card :=
    ((le_div_iff₀ (mul_pos hpH rL)).mp (by linarith only [low])).trans near
  apply fail.not_ge
  apply RothAPWindows.uniform_of_upper A hA hd fit rA hD (by positivity : 0≤5*τ) large budget
  intro u v b hv hb
  have cap : ((A∩window u v b).card:ℝ)≤r k b := by exact_mod_cast window_cap (by omega : 2≤k) free u v b hv
  have den : (b:ℝ)/L+1=((b:ℝ)/N+1/H)*H := by rw [eqN]; field_simp
  calc
    _ ≤ _ := cap.trans (tiles_real k b Lp)
    _ = ((b:ℝ)/N+1/H)*(H*r k L) := by rw [den,mul_assoc]
    _ ≤ _ := arithmetic (by positivity) ((div_le_one nr).mpr (by exact_mod_cast hb))
      (by positivity) mesh small rA.le (mul_pos hpH rL).le available

open Classical in
noncomputable def badWindow (k q s m : ℕ) (τ η : ℝ) : Finset ℕ :=
  (range m).filter fun i ↦ NearBad k q (s+i) τ η

private lemma shifted_count {k q D h : ℕ} (hk : 3≤k) (hq : 2≤q) (hD : 1≤D)
    {τ η : ℝ} (hp : 0<τ) (small : τ≤1/4) (mesh : 1/(q:ℝ)^h≤τ)
    (large : 2≤(D:ℝ)*η) (budget : ((D:ℝ)+1)*(5*τ)≤η) (s m : ℕ) :
    (badWindow k q s m τ η).card ≤ h+(RankinWindows.exceptions k q s m h τ).card := by
  classical
  let E := RankinWindows.exceptions k q s m h τ
  have incl : badWindow k q s m τ η ⊆ range h ∪ E.image (fun i ↦ i+h) := by
    intro z hz
    obtain ⟨zm,bad⟩ := mem_filter.mp hz
    by_cases short : z<h
    · exact mem_union_left _ (mem_range.mpr short)
    let i := z-h
    have add : i+h=z := Nat.sub_add_cancel (by omega)
    have reindex : s+z=(s+i)+h := by omega
    have shifted : NearBad k q ((s+i)+h) τ η := reindex ▸ bad
    have im : i < m := by have := mem_range.mp zm; omega
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr im,
      near_forces_loss hk hq hD hp small mesh large budget shifted⟩,add⟩)
  calc
    _ ≤ _ := card_le_card incl
    _ ≤ (range h).card + (E.image (fun i↦i+h)).card := card_union_le ..
    _ ≤ _ := by rw [card_range]; exact Nat.add_le_add_left card_image_le h

/-- Every translated interval of m exponents contains at most A+B m^(1/(t+1))
bad scales, with one positive near-extremality tolerance fixed over all intervals. -/
theorem uniform_count {k q t : ℕ} (hk : 3≤k) (hq : 2≤q) (ht : 2^t<k) {η : ℝ} (hη : 0<η) :
    ∃ τ A B : ℝ, 0<τ ∧ 0≤A ∧ 0≤B ∧ ∀ s m : ℕ,
      ((badWindow k q s m τ η).card:ℝ) ≤ A+B*(m:ℝ)^(1/((t:ℝ)+1)) := by
  obtain ⟨D,large⟩ := exists_nat_gt (2/η)
  have dr : (0:ℝ)<D := (by positivity : (0:ℝ)<2/η).trans large
  have dp : 0<D := by exact_mod_cast dr
  have geom := ((div_lt_iff₀ hη).mp large).le
  let τ := min (1/4) (η/(5*((D:ℝ)+1)))
  have tp : 0<τ := lt_min (by norm_num) (by positivity)
  have small : τ≤1/4 := min_le_left ..
  have budget : ((D:ℝ)+1)*(5*τ)≤η := by
    have bound : τ≤η/(5*((D:ℝ)+1)) := min_le_right ..
    have := (le_div_iff₀ (show (0:ℝ)<5*((D:ℝ)+1) by positivity)).mp bound
    linarith
  obtain ⟨h,wide⟩ := exists_nat_gt (1/τ)
  have qh : (h:ℝ) ≤ (q:ℝ)^h := by exact_mod_cast (Nat.lt_pow_self (show 1<q by omega)).le
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have mesh : 1/(q:ℝ)^h≤τ := by
    apply (div_le_iff₀ (pow_pos qp h)).mpr
    have := (div_lt_iff₀ tp).mp (wide.trans_le qh)
    linarith
  obtain ⟨U,V,up,vp,bound⟩ := RankinWindows.exceptional_count hk ht hq
  refine ⟨τ,h+h*U/τ,h*V/τ,tp,by positivity,by positivity,?_⟩
  intro s m
  have shifted : ((badWindow k q s m τ η).card:ℝ) ≤
      (h:ℝ)+(RankinWindows.exceptions k q s m h τ).card := by
    exact_mod_cast shifted_count hk hq dp tp small mesh geom budget s m
  have other := bound s m h τ
  have sum := mul_le_mul_of_nonneg_left shifted tp.le
  apply le_of_mul_le_mul_right (a:=τ) _ tp
  field_simp
  nlinarith only [sum,other]

#print axioms window_cap
#print axioms near_forces_loss
#print axioms uniform_count

theorem upper_Banach_density_zero {k q : ℕ} (hk : 3≤k) (hq : 2≤q) {η : ℝ} (hη : 0<η) :
    ∃ τ : ℝ, 0<τ ∧ ∀ s : ℕ → ℕ,
    Tendsto (fun m : ℕ ↦ ((badWindow k q (s m) m τ η).card:ℝ)/m) atTop (𝓝 0) := by
  obtain ⟨τ,A,B,tp,_,_,bound⟩ := uniform_count (t:=1) hk hq (by simp; omega) hη
  refine ⟨τ,tp,?_⟩
  intro s
  have inv : Tendsto (fun m : ℕ ↦ (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have power : Tendsto (fun m : ℕ ↦ (m:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun m : ℕ ↦ A*(m:ℝ)⁻¹+B*(m:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa using (inv.const_mul A).add (power.const_mul B)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall fun m ↦ by positivity
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have mp : (0:ℝ) < m := by exact_mod_cast hm
    have b := bound (s m) m
    norm_num at b
    have cancel : (m:ℝ)^(-(1/2:ℝ))*(m:ℝ) = (m:ℝ)^(1/2:ℝ) := by
      nth_rw 2 [← Real.rpow_one (m:ℝ)]
      rw [← Real.rpow_add mp]; norm_num
    apply (div_le_iff₀ mp).mpr
    rwa [add_mul,mul_assoc,mul_assoc,inv_mul_cancel₀ mp.ne',mul_one,cancel]

#print axioms upper_Banach_density_zero

end ProgressionWindows
