import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic

/-!
# A two-layer Rankin lower bound for five-term progressions

The first sphere avoids nonconstant quadratic progressions of length five.
The second box restricts the squared norms to a reflected translate of the
first set. References: Rankin (1961) and O’Bryant (arXiv:0811.3057).
The convention-conversion and subadditivity lemmas follow the event's merged
reductions Erdos142.erdos_142.variants.lower.R2 and R2.H1.R1.
-/
namespace RankinFive
open Finset

def Quad {α : Type*} [AddCommMonoid α] (a b c d e : α) : Prop :=
  a + 3 • c = 3 • b + d ∧ b + 3 • d = 3 • c + e

def QuadFree (S : Finset ℕ) : Prop :=
  ∀ a∈S, ∀ b∈S, ∀ c∈S, ∀ d∈S, ∀ e∈S, Quad a b c d e → a=b ∧ b=c ∧ c=d ∧ d=e

lemma fourth {a b c d e : ℤ} (one : a+3*c=3*b+d) (two : b+3*d=3*c+e) :
    a^2-4*b^2+6*c^2-4*d^2+e^2=6*(c-2*b+a)^2 := by
  have hd : d=a+3*c-3*b := by omega
  have he : e=b+3*d-3*c := by omega
  rw [he,hd]; ring

lemma second {a b c : ℤ} (h : c-2*b+a=0) : a^2-2*b^2+c^2=2*(b-a)^2 := by
  have hc : c=2*b-a := by omega
  rw [hc]; ring

lemma sphere_rigid {n : ℕ} {a b c d e : Fin n → ℤ}
    (Q1 : ∀ i, a i+3*c i=3*b i+d i) (Q2 : ∀ i, b i+3*d i=3*c i+e i)
    (ab : ∑ i, a i^2=∑ i,b i^2) (bc : ∑ i,b i^2=∑ i,c i^2)
    (cd : ∑ i,c i^2=∑ i,d i^2) (de : ∑ i,d i^2=∑ i,e i^2) :
    a=b ∧ b=c ∧ c=d ∧ d=e := by
  have s4 := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun i _ ↦ fourth (Q1 i) (Q2 i)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at s4
  have z : ∑ i, (c i-2*b i+a i)^2=0 := by omega
  have h (i : Fin n) : c i-2*b i+a i=0 := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (c j-2*b j+a j))).mp z i (mem_univ _)
    exact sq_eq_zero_iff.mp he
  have s2 := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun i _ ↦ second (h i)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at s2
  have zz : ∑ i,(b i-a i)^2=0 := by omega
  have same (i : Fin n) : b i-a i=0 := by
    apply sq_eq_zero_iff.mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (b j-a j))).mp zz i (mem_univ _)
  exact ⟨funext fun i ↦ by have := same i; omega,
    funext fun i ↦ by have := same i; have := h i; omega,
    funext fun i ↦ by have := same i; have := h i; have := Q1 i; omega,
    funext fun i ↦ by have := same i; have := h i; have := Q1 i; have := Q2 i; omega⟩

/-- Decode a weighted sum of four bounded digit vectors without a carry. -/
lemma decode_quad {n s : ℕ} {a b c d : Fin n → ℕ}
    (ha : a∈Behrend.box n s) (hb : b∈Behrend.box n s)
    (hc : c∈Behrend.box n s) (hd : d∈Behrend.box n s)
    (eq : Behrend.map (4*s) a + 3 • Behrend.map (4*s) c =
      3 • Behrend.map (4*s) b + Behrend.map (4*s) d) :
    a+3 • c=3 • b+d := by
  apply Behrend.map_injOn (d := 4*s)
  · intro i
    have := Behrend.mem_box.mp ha i
    have := Behrend.mem_box.mp hc i
    change a i+3*c i<4*s
    omega
  · intro i
    have := Behrend.mem_box.mp hb i
    have := Behrend.mem_box.mp hd i
    change 3*b i+d i<4*s
    omega
  · simpa only [map_add,map_nsmul] using eq

theorem quadratic_free_sphere (n s R : ℕ) :
    QuadFree ((Behrend.sphere n s R).image (Behrend.map (4*s))) := by
  intro A hA B hB C hC D hD E hE
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hC
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hD
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  rintro ⟨q1,q2⟩
  obtain ⟨ha,ar⟩ := mem_filter.mp ha
  obtain ⟨hb,br⟩ := mem_filter.mp hb
  obtain ⟨hc,cr⟩ := mem_filter.mp hc
  obtain ⟨hd,dr⟩ := mem_filter.mp hd
  obtain ⟨he,er⟩ := mem_filter.mp he
  have p := decode_quad ha hb hc hd q1
  have q := decode_quad hb hc hd he q2
  let cast (x : Fin n → ℕ) (i : Fin n) : ℤ := x i
  have powcast (x : Fin n → ℕ) : (∑ i,cast x i^2) = ((∑ i,x i^2 : ℕ) : ℤ) := by simp [cast]
  have := sphere_rigid (a := cast a) (b := cast b) (c := cast c) (d := cast d) (e := cast e)
    (fun i ↦ by dsimp [cast]; exact_mod_cast (show a i+3*c i=3*b i+d i from congrFun p i))
    (fun i ↦ by dsimp [cast]; exact_mod_cast (show b i+3*d i=3*c i+e i from congrFun q i))
    (by simp [powcast,ar,br]) (by simp [powcast,br,cr]) (by simp [powcast,cr,dr]) (by simp [powcast,dr,er])
  have inj : Function.Injective cast := by
    intro x y h; funext i; exact_mod_cast (show (x i : ℤ)=(y i : ℤ) from congrFun h i)
  obtain ⟨p1,p2,p3,p4⟩ := this
  rw [inj p1,inj p2,inj p3,inj p4]
  simp

def energy {n : ℕ} (x : Fin n → ℕ) : ℕ := ∑ i, x i^2

lemma map_lt {b n : ℕ} (_hb : 0<b) (x : Fin n → ℕ) (hx : ∀ i,x i<b) :
    Behrend.map b x < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Behrend.map_succ',pow_succ]
    have a := ih (x ∘ Fin.succ) fun i ↦ hx _
    have bound := Nat.mul_le_mul_right b (show Behrend.map b (x ∘ Fin.succ)+1 ≤ b^n by omega)
    rw [Nat.add_mul,one_mul] at bound
    have := hx 0
    omega

lemma quadratic_set (t d : ℕ) (ht : 0<t) (hd : 0<d) :
    ∃ R ⊆ range ((4*d)^t), QuadFree R ∧ (d:ℝ)^t ≤ (R.card : ℝ)*((t:ℝ)*d^2) := by
  obtain ⟨s,hs⟩ := Behrend.exists_large_sphere t d
  let R := (Behrend.sphere t d s).image (Behrend.map (4*d))
  have bound (x) (hx : x∈Behrend.sphere t d s) (i : Fin t) : x i<4*d := by
    have := Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
    omega
  refine ⟨R,?_,quadratic_free_sphere _ _ _,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (map_lt (by omega : 0<4*d) x (bound x hx))
  · have cnt : R.card=(Behrend.sphere t d s).card :=
      card_image_of_injOn (Behrend.map_injOn.mono fun x hx i ↦ bound x hx i)
    rw [cnt]
    push_cast at hs
    exact (div_le_iff₀ (by positivity)).mp hs

lemma sqstep {a b c d : ℕ} (h1 : a+c=b+b) (h2 : b+d=c+c) :
    a^2+3*c^2=3*b^2+d^2 := by
  zify at h1 h2 ⊢
  have hc : (c:ℤ)=2*b-a := by omega
  have hd : (d:ℤ)=2*c-b := by omega
  rw [hd,hc]; ring

lemma energy_step {n : ℕ} {a b c d : Fin n → ℕ} (p : a+c=b+b) (q : b+d=c+c) :
    energy a+3*energy c=3*energy b+energy d := by
  have h := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun i _ ↦
    sqstep (show a i+c i=b i+b i from congrFun p i) (show b i+d i=c i+c i from congrFun q i)
  simpa only [energy,sum_add_distrib,← mul_sum] using h

lemma decode_mid {n s : ℕ} {a b c : Fin n → ℕ}
    (ha : a∈Behrend.box n s) (hb : b∈Behrend.box n s) (hc : c∈Behrend.box n s)
    (eq : Behrend.map (2*s) a+Behrend.map (2*s) c=Behrend.map (2*s) b+Behrend.map (2*s) b) :
    a+c=b+b := by
  apply Behrend.map_injOn (d := 2*s)
  · intro i
    have := Behrend.mem_box.mp ha i
    have := Behrend.mem_box.mp hc i
    change a i+c i<2*s
    omega
  · intro i
    have := Behrend.mem_box.mp hb i
    change b i+b i<2*s
    omega
  · simpa only [map_add] using eq

def fiber (n s : ℕ) (R : Finset ℕ) (z : ℕ) :=
  ((Behrend.box n s) ×ˢ R).filter (fun xr ↦ energy xr.1+xr.2=z)

def code {n : ℕ} (s : ℕ) (pr : (Fin n → ℕ) × ℕ) := Behrend.map (2*s) pr.1 + 1

lemma fiber_data {n s z : ℕ} {R : Finset ℕ} {v : (Fin n → ℕ) × ℕ} (hv : v∈fiber n s R z) :
    v.1 ∈ Behrend.box n s ∧ v.2∈R ∧ energy v.1+v.2=z := by
  obtain ⟨h,eq⟩ := mem_filter.mp hv
  exact ⟨(mem_product.mp h).1,(mem_product.mp h).2,eq⟩

lemma fiber_free (n s z : ℕ) (R : Finset ℕ) (free : QuadFree R) :
    ¬∃ a d : ℕ, 0<d ∧ ∀ i<5, a+i*d ∈ (fiber n s R z).image (code s) := by
  rintro ⟨u,t,ht,ap⟩
  have pts (i : ℕ) (hi : i<5) :
      ∃ x:Fin n → ℕ, ∃ r, x∈Behrend.box n s ∧ r∈R ∧ energy x+r=z ∧
        Behrend.map (2*s) x+1=u+i*t := by
    obtain ⟨⟨x,r⟩,hx,eq⟩ := mem_image.mp (ap i hi)
    obtain ⟨bx,rr,er⟩ := fiber_data hx
    exact ⟨x,r,bx,rr,er,eq⟩
  obtain ⟨A,a,hA,ha,ra,pa⟩ := pts 0 (by decide)
  obtain ⟨B,b,hB,hb,rb,pb⟩ := pts 1 (by decide)
  obtain ⟨C,c,hC,hc,rc,pc⟩ := pts 2 (by decide)
  obtain ⟨D,d,hD,hd,rd,pd⟩ := pts 3 (by decide)
  obtain ⟨E,e,hE,he,re,pe⟩ := pts 4 (by decide)
  have m1 := decode_mid hA hB hC (by omega)
  have m2 := decode_mid hB hC hD (by omega)
  have m3 := decode_mid hC hD hE (by omega)
  have v1 := energy_step m1 m2
  have v2 := energy_step m2 m3
  have Q : Quad a b c d e := by
    change a+3*c=3*b+d ∧ b+3*d=3*c+e
    omega
  obtain ⟨ab,bc,_,_⟩ := free a ha b hb c hc d hd e he Q
  have S1 : A∈Behrend.sphere n s (energy A) := mem_filter.mpr ⟨hA,rfl⟩
  have S2 : B∈Behrend.sphere n s (energy A) := mem_filter.mpr ⟨hB,by change energy B=energy A; omega⟩
  have S3 : C∈Behrend.sphere n s (energy A) := mem_filter.mpr ⟨hC,by change energy C=energy A; omega⟩
  have AB : A=B := Behrend.threeAPFree_sphere S1 S2 S3 m1
  rw [AB] at pa
  omega

lemma fiber_card (n s z : ℕ) (R : Finset ℕ) :
    ((fiber n s R z).image (code s)).card=(fiber n s R z).card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  obtain ⟨bx,_,ex⟩ := fiber_data hx
  obtain ⟨byy,_,ey⟩ := fiber_data hy
  have f : x.1=y.1 := by
    apply Behrend.map_injOn (d := 2*s)
    · intro i; have := Behrend.mem_box.mp bx i; omega
    · intro i; have := Behrend.mem_box.mp byy i; omega
    · exact Nat.add_right_cancel eq
  apply Prod.ext f
  rw [f] at ex
  omega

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



theorem layer_bound {n s M : ℕ} (hs : 0<s) (hM : 0<M) {R : Finset ℕ} (hR : R⊆range M)
    (rf : QuadFree R) : ∃ T ⊆ Icc 1 ((2*s)^n),
      (¬∃ a d : ℕ, 0<d ∧ ∀ i<5, a+i*d∈T) ∧ s^n*R.card ≤ T.card*(n*s^2+M) := by
  classical
  let V := n*s^2+M
  let X := (Behrend.box n s) ×ˢ R
  let f (pr : (Fin n → ℕ) × ℕ) := energy pr.1+pr.2
  have vpos : 0<V := by dsimp [V]; omega
  have vR : (0:ℝ)<V := by exact_mod_cast vpos
  have maps : ∀ pr∈X, f pr∈range V := by
    intro pr hp
    obtain ⟨hx,hr⟩ := mem_product.mp hp
    have low := Behrend.sum_sq_le_of_mem_box hx
    have up := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.sub_le s 1) 2)
    have rlo := mem_range.mp (hR hr)
    apply mem_range.mpr
    dsimp [f,energy,V]
    omega
  obtain ⟨z,_,large⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps
    (nonempty_range_iff.mpr vpos.ne') (b := (X.card : ℝ)/V) (by
      rw [card_range,nsmul_eq_mul]; field_simp; rfl)
  change (X.card : ℝ)/V ≤ (fiber n s R z).card at large
  let T := (fiber n s R z).image (code s)
  refine ⟨T,?_,fiber_free _ _ _ _ rf,?_⟩
  · intro x hx
    obtain ⟨pr,hp,rfl⟩ := mem_image.mp hx
    have bx := (fiber_data hp).1
    have bound := map_lt (by omega : 0<2*s) pr.1 fun i ↦ by have := Behrend.mem_box.mp bx i; omega
    change Behrend.map (2*s) pr.1 + 1 ∈ _
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · have num := (div_le_iff₀ vR).mp large
    have count : (X.card : ℝ) ≤ ((fiber n s R z).card : ℝ)*V := num
    have Z : X.card ≤ (fiber n s R z).card*V := by exact_mod_cast count
    simpa only [T,fiber_card,X,card_product,Behrend.card_box,V] using Z

theorem nested_bound {k n s t d : ℕ} (hk : 5≤k) (hs : 0<s) (ht : 0<t) (hd : 0<d) :
    s^n*d^t ≤ r k ((2*s)^n) * (n*s^2+(4*d)^t) * (t*d^2) := by
  obtain ⟨R,sub,rf,card⟩ := quadratic_set t d ht hd
  have cr : d^t ≤ R.card*(t*d^2) := by exact_mod_cast card
  obtain ⟨T,hT,tf,amount⟩ := layer_bound hs (pow_pos (by omega : 0<4*d) _) sub rf
  have free : Free T k := fun ⟨a,v,hv,ap⟩ ↦ tf ⟨a,v,hv,fun i hi ↦ ap i (hi.trans_le hk)⟩
  have maxb := witness_lower (by omega : 2≤k) hT free
  calc
    _ ≤ s^n*(R.card*(t*d^2)) := Nat.mul_le_mul_left _ cr
    _ = (s^n*R.card)*(t*d^2) := by ring
    _ ≤ (T.card*(n*s^2+(4*d)^t))*(t*d^2) := Nat.mul_le_mul_right _ amount
    _ ≤ _ := by gcongr



def scale (m : ℕ) := (2*2^(m^2))^m

lemma scale_eq (m : ℕ) : scale m=2^(m^3+m) := by
  simp only [scale,← pow_succ',← pow_mul]
  congr 1
  ring

theorem explicit_scale {k m : ℕ} (hk : 5≤k) (hm : 0<m) :
    scale m ≤ r k (scale m)*(2*m)*2^(7*m) := by
  let s := 2^(m^2)
  let d := 2^(2*m)
  have hs : 0<s := pow_pos (by decide) _
  have hd : 0<d := pow_pos (by decide) _
  have bound := nested_bound (n := m) hk hs hm hd
  have ds : d^m=s^2 := by
    dsimp [s,d]
    rw [← pow_mul,← pow_mul]
    congr 1
    ring
  have big : (4*d)^m=4^m*s^2 := by rw [mul_pow,ds]
  have small : m≤4^m := (Nat.lt_pow_self (by decide : 1<4)).le
  change s^m*d^m ≤ r k (scale m)*(m*s^2+(4*d)^m)*(m*d^2) at bound
  rw [ds,big] at bound
  have cap : m*s^2+4^m*s^2 ≤ 2*4^m*s^2 := by
    have z := Nat.mul_le_mul_right (s^2) small
    nlinarith only [z]
  have absorb : s^m*s^2 ≤ (r k (scale m)*(2*4^m)*(m*d^2))*s^2 := by
    refine bound.trans ?_
    calc
      _ ≤ r k (scale m)*(2*4^m*s^2)*(m*d^2) := by gcongr
      _ = _ := by ring
  have simple := Nat.le_of_mul_le_mul_right absorb (pow_pos hs 2)
  calc
    scale m = 2^m*s^m := mul_pow _ _ _
    _ ≤ 2^m*(r k (scale m)*(2*4^m)*(m*d^2)) := Nat.mul_le_mul_left _ simple
    _ = _ := by
      dsimp only [d]
      rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul,
        show 7*m=(m+2*m)+(2*m)*2 by omega,pow_add,pow_add]
      ring

open Real Filter
open scoped Topology

lemma root_lower (m : ℕ) : (m:ℝ)*(log 2)^(1/3:ℝ) ≤ (log (scale m:ℝ))^(1/3:ℝ) := by
  have ln := log_pos (by norm_num : (1:ℝ)<2)
  have hroot : (((m:ℝ)^3)^(1/3:ℝ))=m := by
    rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _)]
    norm_num
  calc
    _ = (((m:ℝ)^3)*log 2)^(1/3:ℝ) := by rw [mul_rpow (by positivity) ln.le,hroot]
    _ ≤ _ := by
      apply rpow_le_rpow (by positivity) _ (by norm_num)
      rw [scale_eq,Nat.cast_pow,Nat.cast_ofNat,log_pow]
      push_cast
      nlinarith only [mul_nonneg (Nat.cast_nonneg m : (0:ℝ)≤m) ln.le]

lemma scale_tends : Tendsto scale atTop atTop := by
  apply tendsto_atTop_mono (fun m ↦ ?_) tendsto_id
  rw [scale_eq]
  exact (show m≤m^3+m by omega).trans (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<2)))


theorem endpoint {k : ℕ} (hk : 5≤k) {C c : ℝ} (hC : 0<C) (hc : 0<c)
    (upper : ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ C*N*exp (-c*(log (N:ℝ))^(1/3:ℝ))) :
    c ≤ 7*log 2/((log 2)^(1/3:ℝ)) := by
  by_contra! contrary
  let D := c*(log 2)^(1/3:ℝ)-7*log 2
  have logpos := log_pos (by norm_num : (1:ℝ)<2)
  have rootpos : 0<(log 2)^(1/3:ℝ) := by positivity
  have hp : 0<D := by
    dsimp [D]
    linarith only [(div_lt_iff₀ rootpos).mp contrary]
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
  have sphere : (scale m:ℝ) ≤ (r k (scale m):ℝ)*(2*m)*(2:ℝ)^(7*m) := by exact_mod_cast explicit_scale hk hm
  have Npos : (0:ℝ)<scale m := by dsimp [scale]; positivity
  have power : (2:ℝ)^(7*m)=exp ((7*m:ℕ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  rw [power] at sphere
  have root := root_lower m
  have shrink := exp_le_exp.mpr (mul_le_mul_of_nonpos_left root (neg_nonpos.mpr hc.le))
  have up : (r k (scale m) : ℝ) ≤ C*scale m*exp (-c*((m:ℝ)*(log 2)^(1/3:ℝ))) :=
    upperN.trans (mul_le_mul_of_nonneg_left shrink (by positivity))
  have comb := sphere.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right up (by positivity : (0:ℝ)≤2*m)) (exp_nonneg _))
  have rearr : (scale m : ℝ) ≤ scale m * ((2*C*m)*exp (-(D*m))) := by
    refine comb.trans_eq ?_
    push_cast
    rw [show -(D*(m:ℝ))=(-c*((m:ℝ)*(log 2)^(1/3:ℝ)))+(7*m)*log 2 by dsimp [D]; ring,exp_add]
    ring
  have norm := (le_mul_iff_one_le_right Npos).mp rearr
  rw [exp_neg,← div_eq_mul_inv] at norm
  have expUp := (one_le_div (exp_pos _)).mp norm
  have growth := quadratic_le_exp_of_nonneg (mul_nonneg hp.le hmR.le)
  nlinarith only [growth,expUp,mul_lt_mul_of_pos_right large hmR,mul_nonneg hp.le hmR.le]


/-- The exponent in any fixed-length upper estimate has to be at most 1/3. -/
theorem power_limit {k : ℕ} (hk : 5≤k) {C c ε : ℝ} (hC : 0<C) (hc : 0<c)
    (upper : ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ C*N*exp (-c*(log (N:ℝ))^ε)) :
    ε ≤ 1/3 := by
  by_contra! he
  let B := 7*log 2/((log 2)^(1/3:ℝ))+1
  have Bpos : 0<B := by dsimp [B]; positivity
  have grow : Tendsto (fun N : ℕ ↦ (log (N:ℝ))^(ε-1/3)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0<ε-1/3)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have bound : ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ C*N*exp (-B*(log (N:ℝ))^(1/3:ℝ)) := by
    filter_upwards [upper,grow.eventually (eventually_ge_atTop (B/c)),eventually_gt_atTop 1] with N h hlarge hN
    have ln : 0<log (N:ℝ) := log_pos (by exact_mod_cast hN)
    have hB : B ≤ c*(log (N:ℝ))^(ε-1/3) := by
      have v := (div_le_iff₀ hc).mp hlarge
      linarith
    have factor : (log (N:ℝ))^ε=(log (N:ℝ))^(1/3:ℝ)*(log (N:ℝ))^(ε-1/3) := by
      rw [← Real.rpow_add ln]; congr 1; ring
    refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    rw [factor]
    nlinarith only [mul_le_mul_of_nonneg_left hB (rpow_nonneg ln.le (1/3:ℝ))]
  have impossible := endpoint hk hC Bpos bound
  dsimp [B] at impossible
  linarith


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


lemma tiles (k N q : ℕ) : r k (q*N) ≤ q*r k N := by
  induction q with
  | zero =>
    simp only [zero_mul]
    apply csSup_le'
    rintro _ ⟨S,hs,_,rfl⟩
    simpa using Finset.card_le_card hs
  | succ q ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (maxCard_add_le k _ _).trans (Nat.add_le_add_right ih _)

lemma pass_to_shorter {k N M L : ℕ} (hN : 0<N) (order : N≤M) (bound : M≤r k M*L) :
    N≤2*r k N*L := by
  let q := M/N+1
  have slots : M≤q*N := by
    have a := Nat.div_add_mod M N
    have b := Nat.mod_lt M hN
    dsimp [q]
    nlinarith
  have width : q*N≤2*M := by
    have a := Nat.div_mul_le_self M N
    dsimp [q]
    nlinarith
  have monot := (maxCard_monotone k slots).trans (tiles k N q)
  have pack : M≤q*r k N*L := bound.trans (Nat.mul_le_mul_right L monot)
  have mult : M*N≤M*(2*r k N*L) := by
    calc
      _ ≤ (q*r k N*L)*N := Nat.mul_le_mul_right N pack
      _ = (q*N)*(r k N*L) := by ring
      _ ≤ (2*M)*(r k N*L) := Nat.mul_le_mul_right _ width
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left mult (hN.trans_le order)

lemma bracket (N : ℕ) : ∃ j : ℕ, N≤scale (j+1) ∧
    (j:ℝ) ≤ (log (N:ℝ)/log 2)^(1/3:ℝ) := by
  classical
  have someM : ∃ j : ℕ, N≤scale (j+1) := by
    refine ⟨N,?_⟩
    rw [scale_eq]
    exact (show N≤(N+1)^3+(N+1) by omega).trans (Nat.lt_pow_self (by decide : 1<2)).le
  let j := Nat.find someM
  refine ⟨j,Nat.find_spec someM,?_⟩
  by_cases hj : j=0
  · rw [hj,Nat.cast_zero]
    exact rpow_nonneg (div_nonneg (log_natCast_nonneg _) (log_pos (by norm_num)).le) _
  have prev : scale j < N := by
    have min := Nat.find_min someM (m := j-1) (by change j-1<j; omega)
    simpa [show j-1+1=j by omega] using lt_of_not_ge min
  have small : 2^(j^3) ≤ N := (show 2^(j^3) ≤ scale j by
    rw [scale_eq]; exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)).trans prev.le
  have realSmall : (2:ℝ)^(j^3) ≤ N := by exact_mod_cast small
  have logs := log_le_log (by positivity : (0:ℝ)<2^(j^3)) realSmall
  rw [log_pow] at logs
  push_cast at logs
  have j3 := (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr logs
  have cube := rpow_le_rpow (by positivity : (0:ℝ)≤(j:ℝ)^3) j3 (by norm_num : (0:ℝ)≤1/3)
  rwa [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _),show ((3:ℕ):ℝ)*(1/3)=1 by norm_num,rpow_one] at cube

/-- The all-N lower bound, with an explicit polynomial factor. -/
theorem global_lower {k N : ℕ} (hk : 5≤k) (hN : 0<N) :
    let L := (log (N:ℝ)/log 2)^(1/3:ℝ)
    (N:ℝ) ≤ (r k N:ℝ)*(512*(1+L))*exp ((7*log 2)*L) := by
  obtain ⟨j,fit,limit⟩ := bracket N
  let L := (log (N:ℝ)/log 2)^(1/3:ℝ)
  have raw := explicit_scale (m := j+1) hk (Nat.succ_pos _)
  have b := pass_to_shorter hN fit (show scale (j+1) ≤ r k (scale (j+1))*((2*(j+1))*2^(7*(j+1))) by
    simpa only [Nat.mul_assoc] using raw)
  have castb : (N:ℝ) ≤ 2*(r k N:ℝ)*((2*((j:ℝ)+1))*2^(7*(j+1))) := by exact_mod_cast b
  have lpos := log_pos (by norm_num : (1:ℝ)<2)
  have expEq : (2:ℝ)^(7*(j+1)) = 128 * exp ((7*log 2)*(j:ℝ)) := by
    rw [show 7*(j+1)=7*j+7 by omega,pow_add]
    rw [show (7*log 2)*(j:ℝ)=((7*j:ℕ):ℝ)*log 2 by push_cast; ring,exp_nat_mul,exp_log (by norm_num)]
    ring
  rw [expEq] at castb
  change (N:ℝ) ≤ (r k N:ℝ)*(512*(1+L))*exp ((7*log 2)*L)
  calc
    _ ≤ (r k N:ℝ)*(512*(1+(j:ℝ)))*exp ((7*log 2)*(j:ℝ)) := castb.trans_eq (by ring)
    _ ≤ _ := by gcongr

end RankinFive
#print axioms RankinFive.quadratic_free_sphere

#print axioms RankinFive.fiber_free

#print axioms RankinFive.nested_bound

#print axioms RankinFive.explicit_scale

#print axioms RankinFive.endpoint
#print axioms RankinFive.power_limit

#print axioms RankinFive.global_lower
