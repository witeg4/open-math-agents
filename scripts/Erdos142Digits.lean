import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic

/-!
# Progression-free sets when the forbidden length grows

The digit-extraction proof is greedy and applies to an arbitrary finite set.
The conversion of the positive-step predicate uses the merged reduction
Erdos142.erdos_142.variants.lower.R2.H1.R1.
-/
namespace ProgressionDigits
open Finset

def Free (S : Finset ℕ) (k : ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S

lemma reaches_residue {p s : ℕ} (hp : p.Prime) (hs : ¬ p∣s) (a r : ℕ) (hr : r<p) :
    ∃ i<p, (a+i*s)%p=r := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have cop : s.Coprime p := (hp.coprime_iff_not_dvd.mpr hs).symm
  let u : ZMod p := ((r : ZMod p) - a) * (s : ZMod p)⁻¹
  refine ⟨u.val,u.val_lt,?_⟩
  have e : ((a+u.val*s : ℕ) : ZMod p) = (r : ZMod p) := by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
    dsimp [u]
    rw [mul_assoc,mul_comm ((s : ZMod p)⁻¹) _,ZMod.coe_mul_inv_eq_one _ cop]
    ring
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
  change (a+u.val*s)%p=r%p at h
  rwa [Nat.mod_eq_of_lt hr] at h

/-- Once a digit is absent, any progression already aligned at that place
must be aligned at the following place as well. -/
lemma next_place {p m a d r : ℕ} (hp : p.Prime) (hr : r<p) (prev : p^m∣d)
    (avoid : ∀ i<p, ((a+i*d)/p^m)%p ≠ r) : p^(m+1)∣d := by
  obtain ⟨s,rfl⟩ := prev
  have divides : p∣s := by
    by_contra hs
    obtain ⟨i,hi,e⟩ := reaches_residue hp hs (a/p^m) r hr
    apply avoid i hi
    have shuffle : i*(p^m*s)=(p^m)*(i*s) := by ring
    simpa [shuffle,Nat.add_mul_div_left, pow_pos hp.pos] using e
  obtain ⟨w,rfl⟩ := divides
  exact ⟨w,by ring⟩

/-- The least frequent digit contains at most floor(|S|/p) points. -/
lemma thin_digit (S : Finset ℕ) {p : ℕ} (hp : 0<p) (m : ℕ) :
    ∃ r<p, ∃ T ⊆ S, (∀ x∈T, (x/p^m)%p ≠ r) ∧
      S.card*(p-1) ≤ T.card*p ∧ (S.card-T.card)*p ≤ S.card := by
  classical
  let f (x : ℕ) := (x/p^m)%p
  have hlt : S.card < p*(S.card/p+1) := by
    have a := Nat.div_add_mod S.card p
    have b := Nat.mod_lt S.card hp
    nlinarith
  obtain ⟨r,hr,hcard⟩ := exists_card_fiber_lt_of_card_lt_mul
    (s := S) (t := range p) (f := f) (by simpa using hlt)
  let T := S.filter fun x ↦ f x ≠ r
  refine ⟨r,mem_range.mp hr,T,filter_subset _ _,fun x hx ↦ (mem_filter.mp hx).2,?_⟩
  have partition := card_filter_add_card_filter_not (s := S) (fun x ↦ f x = r)
  change (S.filter fun x ↦ f x=r).card + T.card=S.card at partition
  have small : (S.filter fun x ↦ f x=r).card ≤ S.card/p := by omega
  have cap := (Nat.le_div_iff_mul_le hp).mp small
  have deficit : S.card-T.card=(S.filter fun x ↦ f x=r).card := by omega
  refine ⟨?_,by rwa [deficit]⟩
  have pad : p-1+1=p := by omega
  nlinarith only [cap,congrArg (· * p) partition,congrArg (S.card * ·) pad]

theorem extract (S : Finset ℕ) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∃ T ⊆ S, S.card*(p-1)^m ≤ T.card*p^m ∧ (S.card-T.card)*p ≤ m*S.card ∧
      ∀ a d : ℕ, (∀ i<p, a+i*d ∈ T) → p^m∣d := by
  induction m with
  | zero => exact ⟨S,Subset.rfl,by simp,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨U,us,ret,loss,align⟩ := ih
    obtain ⟨r,hr,T,tu,avoid,density,cost⟩ := thin_digit U hp.pos m
    refine ⟨T,tu.trans us,?_,?_,?_⟩
    · have chain := (Nat.mul_le_mul_right (p-1) ret).trans
        (show U.card*p^m*(p-1) ≤ T.card*p*p^m by
          simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right (p^m) density)
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using chain
    · have h1 := card_le_card us
      have h2 := card_le_card tu
      have cut : S.card-T.card=(S.card-U.card)+(U.card-T.card) := by omega
      rw [cut,Nat.add_mul,Nat.succ_mul]
      omega
    · intro a d prog
      exact next_place hp hr (align a d fun i hi ↦ tu (prog i hi)) (fun i hi ↦ avoid _ (prog i hi))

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


theorem maximum_le (k N : ℕ) : r k N ≤ N := by
  apply csSup_le'
  rintro _ ⟨S,hs,_,rfl⟩
  exact (card_le_card hs).trans_eq (Nat.card_Icc _ _)

theorem prime_density {k p N m : ℕ} (hp : p.Prime) (pk : p≤k) (fit : N≤p^m) :
    N*(p-1)^m ≤ r k N*p^m ∧ (N-r k N)*p ≤ m*N := by
  obtain ⟨T,ts,size,loss,aligned⟩ := extract (Icc 1 N) hp m
  have free : Free T k := by
    rintro ⟨a,d,hd,prog⟩
    have hdiv := aligned a d (fun i hi ↦ prog i (hi.trans_le pk))
    have step := Nat.le_of_dvd hd hdiv
    have ap := (mem_Icc.mp (ts (prog 0 (by have := hp.two_le; omega)))).1
    have z := (mem_Icc.mp (ts (prog 1 (by have := hp.two_le; omega)))).2
    simp only [zero_mul,one_mul,add_zero] at ap z
    omega
  have maxb := witness_lower (hp.two_le.trans pk) ts free
  simp only [Nat.card_Icc] at size loss
  simp only [Nat.add_sub_cancel] at size loss
  refine ⟨size.trans (Nat.mul_le_mul_right _ maxb),?_⟩
  exact (Nat.mul_le_mul_right p (Nat.sub_le_sub_left maxb N)).trans loss

open Real
/-- An explicit deficit estimate when the progression length varies. -/
theorem relative_deficit {k N : ℕ} (hk : 3≤k) (hN : 0<N) :
    ((N : ℝ) - r k N)/N ≤ 2/k + 4*(log N/((k : ℝ)*log k)) := by
  obtain ⟨p,hp,half,pk'⟩ := Nat.exists_prime_lt_and_le_two_mul (k/2) (by omega)
  have pk : p≤k := by omega
  have kp : k≤2*p := by omega
  have psq : k≤p^2 := by nlinarith [hp.two_le]
  have npos : (0:ℝ)<N := by exact_mod_cast hN
  have ppos : (0:ℝ)<p := by exact_mod_cast hp.pos
  have kpos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have lk : 0<log (k : ℝ) := log_pos (by exact_mod_cast (show 1<k by omega))
  let t := Nat.log p N
  have fit := (Nat.lt_pow_succ_log_self hp.one_lt N).le
  have natloss := (prime_density hp pk fit).2
  have loss : ((N : ℝ)-r k N)*p ≤ ((t : ℝ)+1)*N := by
    have castloss : (((N-r k N : ℕ) : ℝ))*(p : ℝ) ≤ ((t : ℝ)+1)*N := by dsimp [t]; exact_mod_cast natloss
    simpa only [Nat.cast_sub (maximum_le k N)] using castloss
  have lkp : log (k : ℝ) ≤ 2*log (p : ℝ) := by
    have z : (k:ℝ)≤(p:ℝ)^2 := by exact_mod_cast psq
    simpa using log_le_log kpos z
  have tl : (t : ℝ)*log (p : ℝ) ≤ log (N : ℝ) := by
    have z : (p:ℝ)^t≤(N:ℝ) := by exact_mod_cast Nat.pow_log_le_self p hN.ne'
    simpa using log_le_log (pow_pos ppos t) z
  have tBound : (t : ℝ) ≤ 2*log (N:ℝ)/log (k:ℝ) := by
    apply (le_div_iff₀ lk).2
    nlinarith only [tl,mul_le_mul_of_nonneg_left lkp (Nat.cast_nonneg t : (0:ℝ)≤t)]
  have kpR : (k : ℝ)≤2*p := by exact_mod_cast kp
  have inv : (1 : ℝ)/p ≤ 2/k := (div_le_div_iff₀ ppos kpos).mpr (by linarith)
  calc
    ((N : ℝ)-r k N)/N ≤ ((t : ℝ)+1)/p := (div_le_div_iff₀ npos ppos).mpr loss
    _ = ((t : ℝ)+1)*(1/p) := by ring
    _ ≤ (2*log (N:ℝ)/log (k:ℝ)+1)*(2/k) := by
      exact mul_le_mul (by linarith) inv (by positivity) (by positivity [log_natCast_nonneg N])
    _ = _ := by field_simp; ring


theorem half_density {k N : ℕ} (hk : 4≤k) (hN : N≤(k/2)^(k/4)) :
    N ≤ 2*r k N := by
  obtain ⟨p,hp,half,pk'⟩ := Nat.exists_prime_lt_and_le_two_mul (k/2) (by omega)
  have fit := hN.trans (Nat.pow_le_pow_left half.le (k/4))
  have loss := (prime_density hp (show p≤k by omega) fit).2
  have a := Nat.mul_le_mul_left 2 loss
  have b := Nat.mul_le_mul_right N (show 2*(k/4)≤p by omega)
  have c : (2*(N-r k N))*p ≤ N*p := by nlinarith only [a,b]
  have := Nat.le_of_mul_le_mul_right c hp.pos
  omega

open Filter Asymptotics
open scoped Topology

/-- Almost every point can be retained when log N = o(k log k). -/
theorem growing_length {ι : Type*} {l : Filter ι} {k N : ι → ℕ}
    (hk : Tendsto k l atTop) (hN : ∀ᶠ i in l, 0<N i)
    (scale : (fun i ↦ log (N i : ℝ)) =o[l] (fun i ↦ (k i : ℝ)*log (k i : ℝ))) :
    (fun i ↦ (r (k i) (N i) : ℝ)) ~[l] (fun i ↦ (N i : ℝ)) := by
  have kp : Tendsto (fun i ↦ (k i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hk
  have a : Tendsto (fun i ↦ (2:ℝ)/(k i : ℝ)) l (𝓝 0) := tendsto_const_nhds.div_atTop kp
  have b := scale.tendsto_div_nhds_zero.const_mul 4
  let bound (i : ι) : ℝ := 2/(k i : ℝ)+4*(log (N i : ℝ)/((k i : ℝ)*log (k i : ℝ)))
  have small : Tendsto bound l (𝓝 0) := by simpa [bound] using a.add b
  apply (isEquivalent_iff_tendsto_one (hN.mono fun i hi ↦ by exact_mod_cast hi.ne')).mpr
  change Tendsto (fun i ↦ (r (k i) (N i) : ℝ)/(N i : ℝ)) l (𝓝 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun i ↦ 1-bound i) l (𝓝 1) by simpa using tendsto_const_nhds.sub small)
    tendsto_const_nhds
  · filter_upwards [hk.eventually (eventually_ge_atTop 3),hN] with i hki hni
    have d := relative_deficit hki hni
    have pos : (N i : ℝ) ≠ 0 := by exact_mod_cast hni.ne'
    rw [sub_div,div_self pos] at d
    change 1-(2/(k i : ℝ)+_) ≤ _
    linarith
  · filter_upwards [hN] with i hi
    apply (div_le_one (by exact_mod_cast hi : (0:ℝ)<N i)).mpr
    exact_mod_cast maximum_le (k i) (N i)

end ProgressionDigits
#print axioms ProgressionDigits.extract

#print axioms ProgressionDigits.relative_deficit

#print axioms ProgressionDigits.half_density
#print axioms ProgressionDigits.growing_length
