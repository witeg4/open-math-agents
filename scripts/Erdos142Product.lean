import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic

/-!
# Stability of progression-free extremal counts under short changes of interval

The no-carry construction yields a finite modulus independent of the progression
length. The final theorem allows the length to vary and works along any filter.
The subadditivity, finite maximizer and convention-conversion lemmas are taken
from the merged reductions Erdos142.erdos_142.variants.lower.R2 and R2.H1.R1.
-/
namespace ProgressionProduct
open Finset

def Free (S : Finset ℕ) (k : ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d ∈ S


def pack (h : ℕ) (z : ℕ × ℕ) : ℕ := (z.1-1)*(2*h-1)+(z.2-1)+1

lemma decode {h u v : ℕ} (hu : 0<u) (hv : 0<v) (vb : v≤h) :
    (pack h (u,v)-1)/(2*h-1)+1=u ∧ (pack h (u,v)-1)%(2*h-1)+1=v := by
  have hb : 0<2*h-1 := by omega
  have small : v-1<2*h-1 := by omega
  simp [pack,Nat.mul_comm (u-1) (2*h-1),Nat.mul_add_div hb,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,
    Nat.sub_add_cancel (by omega : 1≤u),Nat.sub_add_cancel (by omega : 1≤v)]

lemma upper_affine {k : ℕ} (U : ℕ → ℕ) (mono : U 0 ≤ U 1)
    (mid : ∀ i, i+2<k → U i+U (i+2)=2*U (i+1)) :
    ∀ i<k, U i=U 0+i*(U 1-U 0) := by
  let e := U 1-U 0
  have start : U 1=U 0+e := by dsimp [e]; omega
  have step : ∀ i, i+1<k → U (i+1)=U i+e := by
    intro i
    induction i with
    | zero => intro _; exact start
    | succ i ih =>
      intro hi
      change U (i+2)=U (i+1)+e
      have a := mid i hi
      have b := ih (by omega)
      omega
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    rw [step i hi,ih (by omega),Nat.succ_mul]
    dsimp [e]
    omega

lemma divide_pair {x y b : ℕ} (small : x%b+y%b<b) : (x+y)/b=x/b+y/b := by
  rw [Nat.add_div (by omega : 0<b)]
  simp [show ¬ b ≤ x%b+y%b by omega]

lemma packet_free {k h m : ℕ} (hk : 3≤k) {A D : Finset ℕ}
    (hA : A ⊆ Icc 1 m) (hD : D ⊆ Icc 1 h) (fa : Free A k) (fd : Free D k) :
    Free ((A ×ˢ D).image (pack h)) k := by
  rintro ⟨a,d,hd,hmem⟩
  let w (i : ℕ) := a+i*d-1
  let b := 2*h-1
  let U (i : ℕ) := w i/b
  let V (i : ℕ) := w i%b
  have dv (i : ℕ) (hi : i<k) : U i+1 ∈ A ∧ V i+1 ∈ D ∧ V i<h := by
    obtain ⟨⟨u,v⟩,hp,e⟩ := mem_image.mp (hmem i hi)
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨vpos,vb⟩ := mem_Icc.mp (hD hv)
    have z := decode (mem_Icc.mp (hA hu)).1 vpos vb
    rw [e] at z
    change w i/b+1=u ∧ w i%b+1=v at z
    change w i/b+1 ∈ A ∧ w i%b+1 ∈ D ∧ w i%b<h
    exact ⟨z.1.symm ▸ hu,z.2.symm ▸ hv,by omega⟩
  have apos : 0<a := by
    obtain ⟨x,_,e⟩ := mem_image.mp (hmem 0 (by omega))
    simpa [pack] using (show 0<pack h x by simp [pack]) |>.trans_le e.le
  have wform (i : ℕ) : w i = a-1+i*d := by dsimp [w]; omega
  have mono : U 0≤U 1 := Nat.div_le_div_right (by simp [wform])
  have mid (i : ℕ) (hi : i+2<k) : U i + U (i+2)=2*U (i+1) := by
    have lo := (dv i (by omega)).2.2
    have mi := (dv (i+1) (by omega)).2.2
    have en := (dv (i+2) hi).2.2
    change w i%b<h at lo
    change w (i+1)%b<h at mi
    change w (i+2)%b<h at en
    have s : w i+w (i+2)=w (i+1)+w (i+1) := by simp only [wform,Nat.add_mul]; ring
    change w i/b+w (i+2)/b = 2*(w (i+1)/b)
    rw [← divide_pair (by dsimp [b] at *; omega),s,divide_pair (by dsimp [b] at *; omega),two_mul]
  have form := upper_affine U mono mid
  by_cases he : U 1-U 0=0
  · apply fd
    refine ⟨V 0+1,d,hd,?_⟩
    intro i hi
    have same : U i=U 0 := by simpa [he] using form i hi
    have z := Nat.div_add_mod (w i) b
    have z0 := Nat.div_add_mod (w 0) b
    change b*U i+V i=w i at z
    change b*U 0+V 0=w 0 at z0
    rw [same,wform] at z
    rw [wform] at z0
    simp only [zero_mul,add_zero] at z0
    convert (dv i hi).2.1 using 1; omega
  · apply fa
    refine ⟨U 0+1,U 1-U 0,by omega,?_⟩
    intro i hi
    convert (dv i hi).1 using 1; have := form i hi; omega

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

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

theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

theorem maxCard_monotone (k : ℕ) : Monotone (Set.IsAPOfLengthFree.maxCard k) := by
  intro M N hMN
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact card_le_maxCard (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

theorem isAPOfLength_translate {t : Set ℕ} {k : ℕ} (ht : t.IsAPOfLength k) (M : ℕ) :
    ((fun x : ℕ ↦ M + x) '' t).IsAPOfLength k := by
  obtain ⟨a, d, hc, ht⟩ := ht
  refine ⟨M + a, d, ?_, ?_⟩
  · have hi : Function.Injective (fun x : ℕ ↦ M + x) := fun _ _ h ↦ Nat.add_left_cancel h
    simpa only [ENat.card_coe_set_eq, hi.encard_image] using hc
  · rw [ht]
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by simp [Nat.add_assoc]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [Nat.add_assoc]⟩

theorem maxCard_add_le (k M N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k (M + N) ≤
      Set.IsAPOfLengthFree.maxCard k M + Set.IsAPOfLengthFree.maxCard k N := by
  classical
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  let L := S.filter fun x ↦ x ≤ M
  let R := S.filter fun x ↦ ¬ x ≤ M
  let T := R.image fun x ↦ x - M
  have hL : L.card ≤ Set.IsAPOfLengthFree.maxCard k M := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · intro t ht h
      apply hfree t _ h
      exact ht.trans (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
  have hT : T.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      have hyMN := (Finset.mem_Icc.mp (hS hyS)).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t ht h
      apply hfree ((fun x : ℕ ↦ M + x) '' t) _ (isAPOfLength_translate h M)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (ht hx)
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      change M + (y - M) ∈ S
      rwa [Nat.add_sub_of_le (by omega : M ≤ y)]
  have hRT : T.card = R.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    have hxM := (Finset.mem_filter.mp hx).2
    have hyM := (Finset.mem_filter.mp hy).2
    change x - M = y - M at h
    omega
  have hLR : L.card + R.card = S.card := Finset.card_filter_add_card_filter_not _
  omega

lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩


theorem product_lower {k : ℕ} (hk : 3 ≤ k) (h m : ℕ) :
    r k h * r k m ≤ r k ((2*h-1)*m) := by
  classical
  obtain ⟨A,hA,fA,cA⟩ := extremizer (by omega : 1<k) m
  obtain ⟨D,hD,fD,cD⟩ := extremizer (by omega : 1<k) h
  let T := (A ×ˢ D).image (pack h)
  have subset : T ⊆ Icc 1 ((2*h-1)*m) := by
    intro x hx
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨u0,ua⟩ := mem_Icc.mp (hA hu)
    obtain ⟨v0,va⟩ := mem_Icc.mp (hD hv)
    have room : v ≤ 2*h-1 := by omega
    have up : u*(2*h-1) ≤ m*(2*h-1) := Nat.mul_le_mul_right _ ua
    have id : u-1+1=u := by omega
    have span := congrArg (· * (2*h-1)) id
    simp only [Nat.add_mul,one_mul] at span
    change (u-1)*(2*h-1)+(v-1)+1 ∈ Icc 1 ((2*h-1)*m)
    rw [Nat.mul_comm (2*h-1) m]
    apply mem_Icc.mpr
    omega
  have count : T.card = A.card*D.card := by
    rw [← Finset.card_product]
    apply card_image_of_injOn
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd e
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    have ab := decode (mem_Icc.mp (hA ha)).1 (mem_Icc.mp (hD hb)).1 (mem_Icc.mp (hD hb)).2
    have cd := decode (mem_Icc.mp (hA hc)).1 (mem_Icc.mp (hD hd)).1 (mem_Icc.mp (hD hd)).2
    change pack h (a,b)=pack h (c,d) at e
    rw [e] at ab
    exact Prod.ext (ab.1.symm.trans cd.1) (ab.2.symm.trans cd.2)
  have bound := witness_lower (by omega : 2≤k) subset
    (packet_free hk hA hD (no_positive_step (by omega) fA) (no_positive_step (by omega) fD))
  rw [count,cA,cD,mul_comm] at bound
  exact bound

lemma full_short {k n : ℕ} (hk : 2≤k) (short : n<k) : n ≤ r k n := by
  have free : Free (Icc 1 n) k := by
    rintro ⟨a,d,hd,hm⟩
    have ha := (mem_Icc.mp (hm 0 (by omega))).1
    have hl := (mem_Icc.mp (hm (k-1) (by omega))).2
    have z := Nat.mul_le_mul_left (k-1) (show 1≤d by omega)
    simp only [zero_mul,add_zero,mul_one] at ha z
    omega
  simpa using witness_lower hk (Finset.Subset.rfl : Icc 1 n ⊆ _) free

theorem cantor_lower {k : ℕ} (hk : 3≤k) (j : ℕ) : 2^j ≤ r k (3^j) := by
  induction j with
  | zero => simpa using (full_short (k := k) (n := 1) (by omega) (by omega))
  | succ j ih =>
    have prod := product_lower hk 2 (3^j)
    have two := full_short (k := k) (n := 2) (by omega) (by omega)
    have both := Nat.mul_le_mul two ih
    norm_num at prod
    simpa only [pow_succ'] using both.trans prod

/-- A uniform modulus for increasing the length by h, valid for every k≥3. -/
theorem uniform_increment {k N h j : ℕ} (hk : 3≤k) (room : (2*h-1)*3^j ≤ N) :
    (r k (N+h)-r k N)*2^j ≤ r k N := by
  have inc : r k (N+h) ≤ r k N+r k h := maxCard_add_le k N h
  have a : r k (N+h)-r k N ≤ r k h := by omega
  have b := cantor_lower hk j
  exact (Nat.mul_le_mul a b).trans ((product_lower hk h (3^j)).trans (maxCard_monotone k room))


open Filter Asymptotics
open scoped Topology

/-- Relative stability holds along arbitrary filters and with varying progression length. -/
theorem perturbation {ι : Type*} {l : Filter ι} {k N h : ι → ℕ}
    (hk : ∀ᶠ i in l, 3≤k i)
    (small : (fun i ↦ (h i : ℝ)) =o[l] (fun i ↦ (N i : ℝ))) :
    (fun i ↦ (r (k i) (N i + h i) : ℝ)) ~[l] (fun i ↦ (r (k i) (N i) : ℝ)) := by
  rw [IsEquivalent,isLittleO_iff]
  intro ε hε
  obtain ⟨j,hj⟩ : ∃ j : ℕ, (1/2 : ℝ)^j < ε :=
    exists_pow_lt_of_lt_one hε (by norm_num)
  have ev := small.bound (show 0 < (1/(2*3^j) : ℝ) by positivity)
  filter_upwards [hk,ev] with i ki hi
  simp only [Real.norm_natCast] at hi
  have hs : (2*(h i))*3^j ≤ N i := by
    have a : (h i : ℝ) ≤ (N i : ℝ)/(2*3^j) := by
      simpa only [one_div,div_eq_inv_mul,mul_one] using hi
    have b := (le_div_iff₀ (by positivity : (0:ℝ)<2*3^j)).mp a
    exact_mod_cast (show 2*(h i : ℝ)*3^j ≤ N i by nlinarith only [b])
  have room := (Nat.mul_le_mul_right (3^j) (Nat.sub_le (2*h i) 1)).trans hs
  have natbound := uniform_increment ki room
  have mono := maxCard_monotone (k i) (Nat.le_add_right (N i) (h i))
  change r (k i) (N i) ≤ r (k i) (N i + h i) at mono
  have mr : (r (k i) (N i) : ℝ) ≤ r (k i) (N i + h i) := by exact_mod_cast mono
  let R : ℝ := r (k i) (N i)
  let D : ℝ := (r (k i) (N i+h i) : ℝ) - R
  have ub : D*(2:ℝ)^j ≤ R := by
    have z : ((r (k i) (N i+h i)-r (k i) (N i) : ℕ) : ℝ)*(2:ℝ)^j ≤ R := by dsimp [R]; exact_mod_cast natbound
    simpa only [D,R,Nat.cast_sub mono] using z
  change ‖D‖ ≤ ε * ‖R‖
  rw [Real.norm_of_nonneg (show 0≤D from sub_nonneg.mpr mr),
    Real.norm_of_nonneg (show 0≤R by dsimp [R]; positivity)]
  calc
    D ≤ R/2^j := (le_div_iff₀ (by positivity)).mpr ub
    _ = (1/2 : ℝ)^j*R := by rw [one_div,inv_pow,div_eq_inv_mul]
    _ ≤ ε*R := mul_le_mul_of_nonneg_right hj.le (by dsimp [R]; positivity)

end ProgressionProduct
#print axioms ProgressionProduct.product_lower
#print axioms ProgressionProduct.uniform_increment

#print axioms ProgressionProduct.perturbation
