import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic

/-!
# Iterated Rankin construction for polynomial progressions

The cutoff for digit decoding depends on progression length and degree only.
The main finite statement is `finite_hierarchy`. For background, see Rankin
(1961) and O'Bryant, arXiv:0811.3057. The exponent is classical.
-/
namespace RankinPolynomial
open Polynomial Finset Filter
open scoped Polynomial

/-- Values at more than twice the degree determine the squared norm polynomial. -/
theorem constant_on_sphere {n k D : ℕ} (Q : Fin n → ℚ[X])
    (degree_bound : ∀ j, (Q j).natDegree ≤ D) (length_bound : 2 * D < k)
    (R : ℚ) (samples : ∀ i : Fin k, ∑ j, ((Q j).eval ((i:ℕ):ℚ))^2 = R) :
    ∀ j, (Q j).degree ≤ 0 := by
  let E : ℚ[X] := ∑ j, Q j ^ 2
  have hdeg : E.natDegree ≤ 2*D :=
    natDegree_sum_le_of_forall_le _ _ fun j _ ↦ natDegree_pow_le_of_le 2 (degree_bound j)
  have hE : E - C R = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin k ↦ ((i:ℕ):ℚ))
    · intro i j h
      apply Fin.ext
      change ((i.val:ℚ)) = (j.val:ℚ) at h
      exact_mod_cast h
    · intro i
      simpa [E, eval_finsetSum] using sub_eq_zero.mpr (samples i)
    · simp only [Fintype.card_fin]
      exact ((natDegree_sub_le _ _).trans (max_le hdeg (by simp))).trans_lt length_bound
  have identity (x : ℚ) : ∑ j, ((Q j).eval x)^2 = R := by
    simpa [E, eval_finsetSum] using congrArg (Polynomial.eval x) (sub_eq_zero.mp hE)
  intro j
  apply ((Q j).isBoundedUnder_abs_atTop_iff).mp
  refine ⟨R+1, eventually_map.mpr (Eventually.of_forall fun x ↦ ?_)⟩
  have hx : ((Q j).eval x)^2 ≤ R := by
    rw [← identity x]
    exact single_le_sum (f := fun i ↦ ((Q i).eval x)^2) (fun i _ ↦ sq_nonneg _) (mem_univ j)
  change |(Q j).eval x| ≤ R + 1
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((Q j).eval x - 1), sq_nonneg ((Q j).eval x + 1), sq_nonneg ((Q j).eval x)]

/-- A base larger than each possible coordinate sum lets us decode any fixed
natural-coefficient relation, in every dimension at once. -/
theorem decode_relation {n m s u : ℕ} (x : Fin m → Fin n → ℕ)
    (box : ∀ j, x j ∈ Behrend.box n s) (a b : Fin m → ℕ)
    (ha : ∑ j, a j ≤ u) (hb : ∑ j, b j ≤ u)
    (encoded : ∑ j, a j • Behrend.map (u*s+1) (x j) =
               ∑ j, b j • Behrend.map (u*s+1) (x j)) :
    ∑ j, a j • x j = ∑ j, b j • x j := by
  have bound (w : Fin m → ℕ) (hw : ∑ j, w j ≤ u) (i : Fin n) :
      (∑ j, w j • x j) i < u*s+1 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ j, w j * s := sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (Behrend.mem_box.mp (box j) i).le
      _ = (∑ j, w j) * s := (sum_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hw
  apply Behrend.map_injOn (d := u*s+1) (bound a ha) (bound b hb)
  simpa only [map_sum, map_nsmul] using encoded

/-- Every rational linear relation on a fixed list can be transported to the
digits in a sufficiently large base. The factor is independent of the box. -/
theorem decode_rational {m : ℕ} (c : Fin m → ℚ) :
    ∃ cutoff : ℕ, ∀ u ≥ cutoff, ∀ (n s : ℕ) (x : Fin m → Fin n → ℕ),
      (∀ j, x j ∈ Behrend.box n s) →
      (∑ j, c j * (Behrend.map (u*s+1) (x j) : ℚ) = 0) →
      ∀ i, ∑ j, c j * (x j i : ℚ) = 0 := by
  obtain ⟨den, hden⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) c
  choose z hz using hden
  have nz : (den.val : ℚ) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero den.property)
  have factor (j : Fin m) : ((z j : ℤ) : ℚ) = (den.val:ℚ) * c j := by
    simpa [zsmul_eq_mul] using hz j
  let a (j : Fin m) := (z j).toNat
  let b (j : Fin m) := (-(z j)).toNat
  have parts (j : Fin m) : (a j : ℚ) - (b j : ℚ) = (den.val : ℚ) * c j := by
    rw [← factor]
    exact_mod_cast (show ((a j : ℕ) : ℤ) - ((b j : ℕ) : ℤ) = z j by dsimp [a,b]; omega)
  have combine (y : Fin m → ℕ) :
      ((∑ j, a j * y j : ℕ) : ℚ) - ((∑ j, b j * y j : ℕ) : ℚ) =
      (den.val : ℚ) * ∑ j, c j * (y j:ℚ) := by
    push_cast
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← sub_mul, parts, mul_assoc]
  refine ⟨max (∑ j, a j) (∑ j, b j), ?_⟩
  intro u hu n s x box h i
  have he := combine (fun j ↦ Behrend.map (u*s+1) (x j))
  simp only [h,mul_zero,sub_eq_zero] at he
  have hnat : ∑ j, a j • Behrend.map (u*s+1) (x j) =
              ∑ j, b j • Behrend.map (u*s+1) (x j) := by exact_mod_cast he
  have decoded := congrFun (decode_relation x box a b ((le_max_left ..).trans hu)
    ((le_max_right ..).trans hu) hnat) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at decoded
  have e := combine fun j ↦ x j i
  rw [decoded,sub_self] at e
  exact (mul_eq_zero.mp e.symm).resolve_left nz

/-- The value vector of a linear functional on a finite power of ℚ is its dot
product with the row consisting of its values on the standard basis. -/
private lemma functional_row {k : ℕ} (f : (Fin k → ℚ) →ₗ[ℚ] ℚ) (y : Fin k → ℚ) :
    ∑ j, f (Pi.single j 1) * y j = f y := by
  have expand : ∑ j, y j • (Pi.single j 1 : Fin k → ℚ) = y := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_rhs => rw [← expand, map_sum]
  apply sum_congr rfl
  intro j _
  simp [mul_comm]

/-- A single base multiplier, depending only on length and degree, guarantees
that each coordinate of an encoded polynomial progression is polynomial. -/
theorem decode_polynomial {k D : ℕ} (hk : D < k) :
    ∃ cutoff : ℕ, ∀ u ≥ cutoff, ∀ (n s : ℕ) (x : Fin k → Fin n → ℕ),
      (∀ j, x j ∈ Behrend.box n s) → ∀ P : ℚ[X], P.natDegree ≤ D →
      (∀ j : Fin k, P.eval ((j:ℕ):ℚ) = Behrend.map (u*s+1) (x j)) →
      ∀ i : Fin n, ∃ Q : ℚ[X], Q.natDegree ≤ D ∧
        ∀ j : Fin k, Q.eval ((j:ℕ):ℚ) = x j i := by
  let v (j : Fin k) : ℚ := (j:ℕ)
  have inj : Function.Injective v := by
    intro i j h
    apply Fin.ext
    dsimp [v] at h
    exact_mod_cast h
  let nodes := Iic (⟨D,hk⟩ : Fin k)
  have card : nodes.card = D+1 := by simp [nodes, Fin.card_Iic]
  let interp := Lagrange.interpolate nodes v
  let f (j : Fin k) : (Fin k → ℚ) →ₗ[ℚ] ℚ :=
    LinearMap.proj j - (Polynomial.leval (v j)).comp interp
  let c (t j : Fin k) := f t (Pi.single j 1)
  choose cutoff hc using fun j ↦ decode_rational (c j)
  refine ⟨univ.sup cutoff, ?_⟩
  intro u hu n s x box P deg samples
  let y (j : Fin k) : ℚ := Behrend.map (u*s+1) (x j)
  have same : P = interp y := by
    apply Lagrange.eq_interpolate_of_eval_eq y inj.injOn
    · rw [card]
      exact (degree_le_of_natDegree_le deg).trans_lt (by exact_mod_cast Nat.lt_succ_self D)
    · exact fun j _ ↦ samples j
  have eqn (t : Fin k) : ∑ j, c t j * y j = 0 := by
    rw [show (∑ j, c t j * y j) = f t y from functional_row (f t) y]
    change y t - (interp y).eval (v t) = 0
    rw [← same]
    exact sub_eq_zero.mpr (samples t).symm
  intro i
  let row (j : Fin k) : ℚ := x j i
  refine ⟨interp row, ?_, ?_⟩
  · apply natDegree_le_of_degree_le
    simpa only [interp, card, Nat.add_sub_cancel] using Lagrange.degree_interpolate_le row (s := nodes) inj.injOn
  · intro t
    have e := hc t u ((le_sup (f := cutoff) (mem_univ t)).trans hu) n s x box (eqn t) i
    change ∑ j, f t (Pi.single j 1) * row j = 0 at e
    rw [functional_row] at e
    change row t - (interp row).eval (v t) = 0 at e
    exact (sub_eq_zero.mp e).symm

/-- Every polynomial progression in the set of the specified length and
degree is constant on the sample positions. -/
def Free (k D : ℕ) (S : Finset ℕ) : Prop :=
  ∀ P : ℚ[X], P.natDegree ≤ D →
    (∀ j : Fin k, ∃ a ∈ S, P.eval ((j:ℕ):ℚ) = a) →
    ∀ j t : Fin k, P.eval ((j:ℕ):ℚ) = P.eval ((t:ℕ):ℚ)

def energy {n : ℕ} (v : Fin n → ℕ) : ℕ := ∑ i, v i ^ 2

noncomputable def layer (n s B z : ℕ) (R : Finset ℕ) : Finset ℕ := by
  classical
  exact ((Behrend.box n s).filter (fun v ↦ ∃ r ∈ R, energy v + r = z)).image (Behrend.map B)

/-- One Rankin iteration. The allowed reflected squared radii form a set
with no nonconstant degree-2D progression. The resulting integers exclude
degree-D progressions at the same length, in all sufficiently large bases. -/
theorem layer_free {k D : ℕ} (length_bound : 2*D < k) :
    ∃ cutoff : ℕ, ∀ u ≥ cutoff, ∀ (n s z : ℕ) (R : Finset ℕ), Free k (2*D) R →
      Free k D (layer n s (u*s+1) z R) := by
  classical
  obtain ⟨cutoff,decode⟩ := decode_polynomial (k := k) (D := D) (by omega)
  refine ⟨cutoff, ?_⟩
  intro u hu n s z R hR P deg hP
  have witnesses (j : Fin k) : ∃ v ∈ Behrend.box n s, ∃ r ∈ R,
      energy v + r = z ∧ P.eval ((j:ℕ):ℚ) = Behrend.map (u*s+1) v := by
    obtain ⟨a,ha,he⟩ := hP j
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨hv, r,hr,eq⟩ := mem_filter.mp hv
    exact ⟨v,hv,r,hr,eq,he⟩
  choose x box r hr radius values using witnesses
  choose Q degreeQ sampleQ using decode u hu n s x box P deg values
  let E : ℚ[X] := ∑ i, Q i ^ 2
  let F := C (z : ℚ) - E
  have degE : E.natDegree ≤ 2*D :=
    natDegree_sum_le_of_forall_le _ _ fun j _ ↦ natDegree_pow_le_of_le 2 (degreeQ j)
  have degF : F.natDegree ≤ 2*D :=
    (natDegree_sub_le _ _).trans (max_le (by simp) degE)
  have energyEq (j : Fin k) : E.eval ((j:ℕ):ℚ) = (energy (x j) : ℚ) := by
    simp [E,energy,eval_finsetSum,sampleQ]
  have evalF (j : Fin k) : F.eval ((j:ℕ):ℚ) = (r j : ℚ) := by
    change (C _ - E).eval _ = _
    rw [eval_sub,eval_C,energyEq]
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (radius j).symm.trans (Nat.add_comm ..))
  have sameR := hR F degF fun j ↦ ⟨r j,hr j,evalF j⟩
  let first : Fin k := ⟨0,by omega⟩
  have sameE (j : Fin k) : energy (x j) = energy (x first) := by
    have h := sameR j first
    rw [evalF,evalF] at h
    have hr' : r j = r first := by exact_mod_cast h
    have e := radius j
    rw [hr'] at e
    exact Nat.add_right_cancel (e.trans (radius first).symm)
  have rigid := constant_on_sphere Q degreeQ length_bound (energy (x first)) (fun j ↦ by
    simpa only [E, eval_finsetSum, eval_pow] using (energyEq j).trans (congrArg Nat.cast (sameE j)))
  intro j t
  rw [values,values]
  have same : x j = x t := by
    funext i
    have cq := eq_C_of_degree_le_zero (rigid i)
    have eq : (Q i).eval ((j:ℕ):ℚ) = (Q i).eval ((t:ℕ):ℚ) := by rw [cq,eval_C,eval_C]
    rw [sampleQ,sampleQ] at eq
    exact_mod_cast eq
  rw [same]

private lemma map_lt {b n : ℕ} (x : Fin n → ℕ) (hx : ∀ i,x i<b) :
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

/-- Quantitative pigeonhole principle for a layer, with explicit ambient
interval and the number of possible sums of a squared norm and a radius. -/
theorem layer_size {n s B M : ℕ} (base : s ≤ B) (pos : 0<M)
    {R : Finset ℕ} (support : R ⊆ range M) :
    ∃ z, layer n s B z R ⊆ range (B^n) ∧
      s^n * R.card ≤ (layer n s B z R).card * (n*s^2+M) := by
  classical
  let V := n*s^2+M
  let X := (Behrend.box n s) ×ˢ R
  let f (p : (Fin n → ℕ) × ℕ) := energy p.1 + p.2
  have vpos : 0<V := by dsimp [V]; omega
  have vR : (0:ℝ)<V := by exact_mod_cast vpos
  have maps : ∀ p ∈ X, f p ∈ range V := by
    intro p hp
    obtain ⟨hx,hr⟩ := mem_product.mp hp
    have low := Behrend.sum_sq_le_of_mem_box hx
    have up := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.sub_le s 1) 2)
    have rlo := mem_range.mp (support hr)
    apply mem_range.mpr
    dsimp [f,energy,V]
    omega
  obtain ⟨z,_,large⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps
    (nonempty_range_iff.mpr vpos.ne') (b := (X.card : ℝ)/V) (by
      rw [card_range,nsmul_eq_mul]; field_simp; rfl)
  let F := X.filter fun p ↦ f p=z
  have bounds {v : Fin n → ℕ} (h : v∈Behrend.box n s) (i : Fin n) : v i < B :=
    (Behrend.mem_box.mp h i).trans_le base
  have facts {p} (h : p∈F) : p.1∈Behrend.box n s ∧ p.2∈R ∧ energy p.1+p.2=z := by
    obtain ⟨hp,eq⟩ := mem_filter.mp h
    exact ⟨(mem_product.mp hp).1,(mem_product.mp hp).2,eq⟩
  have card : F.card ≤ (layer n s B z R).card := by
    apply card_le_card_of_injOn (fun p ↦ Behrend.map B p.1)
    · intro p hp
      obtain ⟨box,hr,eq⟩ := facts hp
      exact mem_image.mpr ⟨p.1,mem_filter.mpr ⟨box,p.2,hr,eq⟩,rfl⟩
    · intro p hp q hq eq
      obtain ⟨bp,_,ep⟩ := facts hp
      obtain ⟨bq,_,eq'⟩ := facts hq
      have h : p.1 = q.1 := Behrend.map_injOn (bounds bp) (bounds bq) eq
      apply Prod.ext h
      rw [h] at ep
      omega
  refine ⟨z, ?_, ?_⟩
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (map_lt v (bounds (mem_filter.mp hv).1))
  · change (X.card : ℝ)/V ≤ (F.card : ℝ) at large
    have hr := (div_le_iff₀ vR).mp large
    have hn : X.card ≤ F.card*V := by exact_mod_cast hr
    simpa only [X,V,card_product,Behrend.card_box] using hn.trans (Nat.mul_le_mul_right V card)

/-- One quantitative step with aligned powers of two. If the input has
inverse density at most K in [0,2^(2a)), the output interval's logarithm
is m times larger, and the inverse density grows by an explicit factor. -/
theorem aligned_step {k D u A a m K : ℕ}
    (stage : ∀ n s z R, Free k (2*D) R → Free k D (layer n s (u*s+1) z R))
    (u_pos : 1 ≤ u) (capacity : u+1 ≤ 2^A) (scale : A ≤ a)
    {R : Finset ℕ} (hR : R ⊆ range (2^(2*a))) (rf : Free k (2*D) R)
    (sizeR : 2^(2*a) ≤ R.card*K) :
    ∃ T ⊆ range (2^(2*a*m)), Free k D T ∧
      2^(2*a*m) ≤ T.card * (K * ((2*m+1)*2^(A*(2*m)))) := by
  let n := 2*m
  let s := 2^(a-A)
  let M := 2^(2*a)
  let B := u*s+1
  have spos : 0<s := pow_pos (by decide) _
  have Mp : 0<M := pow_pos (by decide) _
  have scale_eq : s*2^A = 2^a := by
    rw [← pow_add, Nat.sub_add_cancel scale]
  have sB : s≤B := by
    have := Nat.mul_le_mul_right s u_pos
    dsimp [B]; omega
  have base_bound : B ≤ 2^a := by
    rw [← scale_eq,mul_comm]
    have h := Nat.mul_le_mul_right s capacity
    dsimp [B]
    rw [Nat.add_mul,one_mul] at h
    omega
  have factor : s^n * 2^(A*n) = 2^(2*a*m) := by
    rw [pow_mul 2 A n,← mul_pow,scale_eq,← pow_mul]
    congr 1
    dsimp [n]; ring
  have small : s^2 ≤ M := by
    have h := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le a A)) 2
    simpa only [s,M,← pow_mul,Nat.mul_comm a 2] using h
  obtain ⟨z,sub,count⟩ := layer_size (n := n) sB Mp hR
  let T := layer n s B z R
  have bounded : B^n ≤ 2^(2*a*m) := by
    have eq : (2^a)^n = 2^(2*a*m) := by rw [← pow_mul]; congr 1; dsimp [n]; ring
    exact (Nat.pow_le_pow_left base_bound n).trans_eq eq
  refine ⟨T, sub.trans (range_mono bounded),stage n s z R rf,?_⟩
  have loss : n*s^2+M ≤ (n+1)*M := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left n small) M
  have cnt : s^n*R.card ≤ T.card*((n+1)*M) :=
    count.trans (Nat.mul_le_mul_left T.card loss)
  refine Nat.le_of_mul_le_mul_right ?_ Mp
  calc
    2^(2*a*m)*M ≤ 2^(2*a*m)*(R.card*K) := Nat.mul_le_mul_left _ sizeR
    _ = (s^n*R.card)*(K*2^(A*n)) := by rw [← factor]; ring
    _ ≤ (T.card*((n+1)*M))*(K*2^(A*n)) := Nat.mul_le_mul_right _ cnt
    _ = _ := by dsimp [n]; ring

def ambient (A m t : ℕ) : ℕ := 2^(2*A*m^(t+1))
def penalty (A m t : ℕ) : ℕ := 2^(2*A*m) * ((2*m+1)*2^(A*(2*m)))^t

/-- All layers can use one fixed base multiplier, independent of the scale m.
Their number is unrestricted as long as 2^t D < k. -/
theorem iterate (t k D : ℕ) (hk : 2^t*D < k) :
    ∃ U : ℕ, ∀ u ≥ U, ∀ A, u+1 ≤ 2^A → ∀ m : ℕ, 0 < m →
      ∃ S ⊆ range (ambient A m t), Free k D S ∧ ambient A m t ≤ S.card * penalty A m t := by
  induction t generalizing D with
  | zero =>
    refine ⟨1, ?_⟩
    intro u hu A cap m hm
    refine ⟨{0}, ?_, ?_, ?_⟩
    · simpa using (show 0 < ambient A m 0 from pow_pos (by decide) _)
    · intro P _ vals j l
      have h (i : Fin k) : P.eval ((i:ℕ):ℚ) = 0 := by
        obtain ⟨x,hx,eq⟩ := vals i
        simpa [mem_singleton.mp hx] using eq
      rw [h,h]
    · simp [ambient,penalty]
  | succ t ih =>
    have under : 2^t*(2*D)<k := by simpa only [pow_succ, Nat.mul_assoc] using hk
    have outer : 2*D<k := by
      have one : 1 ≤ 2^t := Nat.one_le_pow _ _ (by decide)
      nlinarith [Nat.mul_le_mul_right (2*D) one]
    obtain ⟨Ui,inside⟩ := ih (2*D) under
    obtain ⟨Uo,outside⟩ := layer_free (k := k) (D := D) outer
    refine ⟨max 1 (max Ui Uo), ?_⟩
    intro u hu A cap m hm
    have one : 1≤u := (le_max_left ..).trans hu
    have hi : Ui≤u := (le_max_left ..).trans ((le_max_right ..).trans hu)
    have ho : Uo≤u := (le_max_right ..).trans ((le_max_right ..).trans hu)
    obtain ⟨R,hR,rf,sz⟩ := inside u hi A cap m hm
    let a := A*m^(t+1)
    have sc : A≤a := by
      have h := Nat.mul_le_mul_left A (Nat.one_le_pow (t+1) m hm)
      simpa [a] using h
    have eq1 : 2^(2*a) = ambient A m t := by dsimp [a,ambient]; rw [Nat.mul_assoc]
    have eq2 : 2^(2*a*m) = ambient A m (t+1) := by
      dsimp [a,ambient]
      rw [pow_succ m (t+1)]
      congr 1
      ring
    obtain ⟨T,hT,tf,cnt⟩ := aligned_step (m := m) (a := a) (A := A) (K := penalty A m t)
      (outside u ho) one cap sc (eq1 ▸ hR) rf (eq1 ▸ sz)
    refine ⟨T,eq2 ▸ hT,tf,?_⟩
    rw [eq2] at cnt
    simpa only [penalty,pow_succ,mul_assoc] using cnt

/-- The loss of each iteration is exponential in m, while the logarithm
of the ambient interval is a polynomial of degree t+1 in m. -/
theorem finite_hierarchy (k D t : ℕ) (hk : 2^t*D < k) :
    ∃ A C : ℕ, 0<A ∧ 0<C ∧ ∀ m : ℕ, 0<m →
      ∃ S ⊆ range (ambient A m t), Free k D S ∧
        ambient A m t ≤ S.card * 2^(C*m) := by
  obtain ⟨u, hu⟩ := iterate t k D hk
  let A := u+1
  let C := 2*A+(2+2*A)*t
  have cap : u+1 ≤ 2^A := (Nat.lt_pow_self (by decide : 1<2)).le
  refine ⟨A,C,by dsimp [A]; omega,by dsimp [C,A]; positivity,?_⟩
  intro m hm
  obtain ⟨S,hS,free,sz⟩ := hu u le_rfl A cap m hm
  refine ⟨S,hS,free,sz.trans (Nat.mul_le_mul_left _ ?_)⟩
  have lin : 2*m+1 ≤ 2^(2*m) := Nat.lt_pow_self (by decide : 1<2)
  calc
    penalty A m t ≤ 2^(2*A*m) * (2^(2*m)*2^(A*(2*m)))^t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ lin) _)
    _ = 2^(C*m) := by
      rw [← pow_add,← pow_mul,← pow_add]
      congr 1
      dsimp [C]; ring

#print axioms finite_hierarchy

#print axioms iterate

#print axioms aligned_step

#print axioms layer_size

#print axioms layer_free

#print axioms decode_polynomial

#print axioms decode_rational

#print axioms constant_on_sphere
#print axioms decode_relation
end RankinPolynomial
