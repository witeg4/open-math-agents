import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.SetTheory.Cardinal.Finite
/-!
# A counting interpretation for all k-central binomial coefficients

The finite type in the submitted statement is copied verbatim below. A primitive
necklace supplies the available colors for each part size. The proof proceeds
through orbit divisibility, decomposition by least period, and a marked-part
bijection. See CentralNecklaces.md for the mathematical argument.
-/

namespace CentralNecklace
open Finset

/-- Translation orbits have size divisible by k whenever the translation group
has k² elements, exponent dividing k, and cyclic point stabilizers. -/
theorem orbit_multiple {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    (k : ℕ) (x : X) [Fintype (MulAction.orbit G x)] [Fintype (MulAction.stabilizer G x)]
    [IsCyclic (MulAction.stabilizer G x)] (size : Fintype.card G = k*k)
    (ex : ∀ g : G, g^k = 1) :
    k ∣ Fintype.card (MulAction.orbit G x) := by
  let H := MulAction.stabilizer G x
  have hd : Fintype.card H ∣ k := by
    rw [← Nat.card_eq_fintype_card, ← IsCyclic.exponent_eq_card]
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro g
    exact Subtype.ext (by simpa using ex (g : G))
  obtain ⟨z,hz⟩ := hd
  have orb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G:=G) x
  rw [size] at orb
  refine ⟨z,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=H))
  calc
    _ = k*k := orb
    _ = (k*z)*Fintype.card H := by conv_lhs => rhs; rw [hz]
                                   ring

/-- A multiset construction with logarithmic-derivative coefficients k^(2i+1)
has exactly the claimed k-central coefficients. -/
theorem factorial_count (k : ℕ) (P : ℕ → ℕ) (base : P 0 = 1)
    (mark : ∀ n, (n+1)*P (n+1) = ∑ i ∈ range (n+1), k^(2*i+1)*P (n-i))
    (n : ℕ) : n.factorial * P n = k^n * ∏ m ∈ range n, (1+k*m) := by
  have step (m : ℕ) : (m+1)*P (m+1) = k*(1+k*m)*P m := by
    cases m with
    | zero => simpa using mark 0
    | succ m =>
      rw [mark, Finset.sum_range_succ', show 2*0+1=1 by decide, pow_one, Nat.sub_zero]
      have shift : ∀ i ∈ range (m+1),
          k^(2*(i+1)+1)*P (m+1-(i+1)) = k^2*(k^(2*i+1)*P (m-i)) := by
        intro i hi
        rw [show 2*(i+1)+1=2+(2*i+1) by omega,pow_add,Nat.add_sub_add_right]
        ring
      rw [sum_congr rfl shift, ← mul_sum, ← mark m]
      ring
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ, prod_range_succ]
    calc
      _ = n.factorial*((n+1)*P (n+1)) := by ring
      _ = k*(1+k*n)*(n.factorial*P n) := by rw [step]; ring
      _ = _ := by rw [ih]; ring

section Symmetries
variable {A C : Type*} [AddCommGroup A] [AddCommGroup C]

/-- A simultaneous translation of letters and shift of positions preserving
an indexed word on a cyclic group of positions. -/
def symmetries (w : C → A) : AddSubgroup (A × C) where
  carrier := {g | ∀ i, w (i+g.2) = w i + g.1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i
    change w (i+(a.2+b.2)) = w i + (a.1+b.1)
    rw [← add_assoc,hb,ha,add_assoc]
  neg_mem' := by
    intro a ha i
    change w (i+ -a.2) = w i + -a.1
    have t := ha (i+ -a.2)
    simp only [neg_add_cancel_right] at t
    rw [t]
    abel

private def shift (w : C → A) : symmetries w →+ C :=
  (AddMonoidHom.snd A C).comp (symmetries w).subtype

private def translation (w : C → A) : symmetries w →+ A :=
  (AddMonoidHom.fst A C).comp (symmetries w).subtype

theorem shift_injective (w : C → A) : Function.Injective (shift w) := by
  intro a b hab
  have eq : a.val.2 = b.val.2 := hab
  have ha := a.property (0:C)
  have hb := b.property (0:C)
  simp only [zero_add] at ha hb
  rw [eq,hb] at ha
  exact Subtype.ext (Prod.ext (add_left_cancel ha.symm) eq)

theorem translation_injective (w : C → A)
    (primitive : ∀ s, (∀ i, w (i+s) = w i) → s=0) :
    Function.Injective (translation w) := by
  intro a b hab
  have eq : a.val.1 = b.val.1 := hab
  have zero : a.val.2 - b.val.2 = 0 := primitive _ (by
    intro i
    have h₁ := a.property (i-b.val.2)
    have h₂ := b.property (i-b.val.2)
    rw [sub_add_cancel] at h₂
    calc
      w (i+(a.val.2-b.val.2)) = w ((i-b.val.2)+a.val.2) := by congr 1; abel
      _ = _ := h₁
      _ = w i := by rw [eq,← h₂])
  exact Subtype.ext (Prod.ext eq (sub_eq_zero.mp zero))

theorem symmetry_order_dvd [IsAddCyclic C] (w : C → A) (k : ℕ)
    (expo : ∀ a : A, k • a = 0)
    (primitive : ∀ s, (∀ i, w (i+s) = w i) → s=0) :
    Nat.card (symmetries w) ∣ k := by
  let : IsAddCyclic (symmetries w) := isAddCyclic_of_injective (shift w) (shift_injective w)
  rw [← IsAddCyclic.exponent_eq_card]
  apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
  intro g
  apply translation_injective w primitive
  rw [map_nsmul,map_zero,expo]

end Symmetries


/-- A word with trivial rotational stabilizer. -/
def Primitive (A C : Type*) [AddCommGroup C] :=
  {w : C → A // ∀ s, (∀ i, w (i+s)=w i) → s=0}

namespace Primitive
variable {A C : Type*} [AddCommGroup A] [AddCommGroup C]
instance [Finite A] [Finite C] : Finite (Primitive A C) := by
  unfold Primitive
  infer_instance

private def moved (g : A × C) (w : Primitive A C) : Primitive A C :=
  ⟨fun i => w.val (i+g.2)-g.1, by
    intro s hs
    apply w.property s
    intro i
    have h := hs (i-g.2)
    change w.val ((i-g.2+s)+g.2)-g.1 = w.val ((i-g.2)+g.2)-g.1 at h
    simpa only [show i-g.2+s+g.2=i+s by abel, sub_add_cancel, sub_left_inj] using h⟩

private instance : AddAction (A × C) (Primitive A C) where
  vadd := moved
  zero_vadd w := by
    apply Subtype.ext; funext i
    change w.val (i+0)-0 = w.val i
    simp
  add_vadd g h w := by
    apply Subtype.ext; funext i
    change w.val (i+(g.2+h.2))-(g.1+h.1) = w.val ((i+g.2)+h.2)-h.1-g.1
    rw [add_assoc]; abel

private theorem stabilizer_eq (w : Primitive A C) :
    AddAction.stabilizer (A × C) w = symmetries w.val := by
  ext g
  change (moved g w = w) ↔ _
  constructor
  · intro h i
    have hi := congrFun (congrArg Subtype.val h) i
    exact sub_eq_iff_eq_add.mp hi
  · intro h
    apply Subtype.ext; funext i
    exact sub_eq_iff_eq_add.mpr (h i)

/-- The number of primitive indexed words is divisible by k times the
number of positions. Thus the palette of parts has an integral size. -/
theorem card_divisibility [Finite A] [Finite C] [IsAddCyclic C]
    (k : ℕ) (size : Nat.card A = k*k) (expo : ∀ a : A, k • a = 0) :
    k * Nat.card C ∣ Nat.card (Primitive A C) := by
  classical
  let X := Primitive A C
  let G := A × C
  let Ω := AddAction.orbitRel.Quotient G X
  let : Fintype A := Fintype.ofFinite _
  let : Fintype C := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  let : Fintype Ω := Fintype.ofFinite _
  let (x : X) : Fintype (AddAction.orbit G x) := Fintype.ofFinite _
  let (x : X) : Fintype (AddAction.stabilizer G x) := Fintype.ofFinite _
  change k * Nat.card C ∣ Nat.card X
  rw [@Nat.card_eq_fintype_card X, Fintype.card_congr (AddAction.selfEquivSigmaOrbits G X), Fintype.card_sigma]
  apply Finset.dvd_sum
  intro q _
  let w : X := q.out
  let H := AddAction.stabilizer G w
  have hd : Fintype.card H ∣ k := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (AddAction.stabilizer (A × C) w) ∣ k
    rw [stabilizer_eq]
    exact symmetry_order_dvd w.val k expo w.property
  obtain ⟨z,hz⟩ := hd
  have orb := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (G:=G) w
  have sz : Fintype.card G = (k*k)*Nat.card C := by
    change Fintype.card (A × C) = _
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, size, Nat.card_eq_fintype_card]
  rw [sz] at orb
  refine ⟨z,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=H))
  calc
    _ = (k*k)*Nat.card C := orb
    _ = _ := by conv_lhs => lhs; rhs; rw [hz]
                ring
end Primitive

end CentralNecklace




namespace CentralNecklace.Periods
open Finset Function
variable {A : Type*}

def shift (w : ℕ → A) (i : ℕ) := w (i+1)

private theorem it (w : ℕ → A) (d i : ℕ) : (shift^[d] w) i = w (i+d) := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    change (shift^[d] w) (i+1) = _
    rw [ih]
    congr 1
    omega

theorem per_iff (w : ℕ → A) (d : ℕ) : IsPeriodicPt shift d w ↔ ∀ i, w (i+d)=w i := by
  change shift^[d] w = w ↔ _
  rw [funext_iff]
  simp only [it]

def expand {d : ℕ} (hd : 0<d) (w : Fin d → A) (i : ℕ) : A :=
  w ⟨i%d,Nat.mod_lt _ hd⟩

theorem expand_per {d : ℕ} (hd : 0<d) (w : Fin d → A) : IsPeriodicPt shift d (expand hd w) := by
  rw [per_iff]; intro i
  simp [expand]

private theorem mod_val {d : ℕ} (hd : 0<d) (w : ℕ → A) (h : IsPeriodicPt shift d w)
    (i : ℕ) : w (i%d)=w i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i<d
    · rw [Nat.mod_eq_of_lt small]
    · have le : d ≤ i := by omega
      rw [Nat.mod_eq_sub_mod le, ih (i-d) (by omega), ← (per_iff w d).mp h (i-d), Nat.sub_add_cancel le]

def allEquiv {d : ℕ} (hd : 0<d) : (Fin d → A) ≃ {w : ℕ → A // IsPeriodicPt shift d w} where
  toFun w := ⟨expand hd w, expand_per hd w⟩
  invFun w i := w.val i.val
  left_inv w := by funext i; simp [expand, Nat.mod_eq_of_lt i.isLt]
  right_inv w := by apply Subtype.ext; funext i; exact mod_val hd w.val w.property i

variable {d : ℕ} [NeZero d]
private def prim (w : Fin d → A) := ∀ s : Fin d, (∀ i, w (i+s)=w i) → s=0

theorem prim_iff (w : Fin d → A) (hd : 0<d) :
    prim w ↔ minimalPeriod shift (expand hd w) = d := by
  let m := minimalPeriod shift (expand hd w)
  have dp := expand_per hd w
  have pos : 0<m := dp.minimalPeriod_pos hd
  have le : m≤d := dp.minimalPeriod_le hd
  constructor
  · intro hp
    by_contra h
    have lt : m<d := lt_of_le_of_ne le h
    let s : Fin d := ⟨m,lt⟩
    have ps := (per_iff _ m).mp (isPeriodicPt_minimalPeriod shift (expand hd w))
    have hper : ∀ i : Fin d, w (i+s)=w i := by
      intro i
      have e := ps i.val
      simpa [expand,Fin.add_def,s,Nat.mod_eq_of_lt i.isLt] using e
    have eq := congrArg Fin.val (hp s hper)
    change m=0 at eq
    omega
  · intro hm s hs
    have sp : IsPeriodicPt shift s.val (expand hd w) := by
      rw [per_iff]; intro i
      let r : Fin d := ⟨i%d,Nat.mod_lt _ hd⟩
      have h := hs r
      change w ⟨(i+s.val)%d,_⟩ = _
      convert h using 1 <;> simp [r,expand,Fin.add_def,Nat.mod_add_mod]
    have div := sp.minimalPeriod_dvd
    rw [hm] at div
    apply Fin.ext
    change s.val=0
    exact Nat.eq_zero_of_dvd_of_lt div s.isLt

def exactEquiv (hd : 0<d) : {w : Fin d → A // prim w} ≃
    {w : ℕ → A // minimalPeriod shift w = d} where
  toFun w := ⟨expand hd w.val, (prim_iff w.val hd).mp w.property⟩
  invFun w := ⟨fun i => w.val i.val, by
    apply (prim_iff _ hd).mpr
    have h : IsPeriodicPt shift d w.val := isPeriodicPt_iff_minimalPeriod_dvd.mpr (by rw [w.property])
    have e : expand hd (fun i : Fin d => w.val i.val) = w.val := funext (mod_val hd w.val h)
    rw [e]; exact w.property⟩
  left_inv w := by apply Subtype.ext; funext i; simp [expand,Nat.mod_eq_of_lt i.isLt]
  right_inv w := by
    apply Subtype.ext; funext i
    exact mod_val hd w.val (isPeriodicPt_iff_minimalPeriod_dvd.mpr (by rw [w.property])) i


/-- A periodic sequence decomposes by its exact least period. -/
noncomputable def byPeriod (n : ℕ) (hn : 0<n) :
    {w : ℕ → A // IsPeriodicPt shift n w} ≃
    Σ r : ↥n.divisors, {w : ℕ → A // minimalPeriod shift w = r.val} where
  toFun w := ⟨⟨minimalPeriod shift w.val, Nat.mem_divisors.mpr ⟨w.property.minimalPeriod_dvd,hn.ne'⟩⟩,
    ⟨w.val,rfl⟩⟩
  invFun r := ⟨r.2.val, isPeriodicPt_iff_minimalPeriod_dvd.mpr
    (by rw [r.2.property]; exact (Nat.mem_divisors.mp r.1.property).1)⟩
  left_inv _ := rfl
  right_inv r := by
    obtain ⟨⟨v,hv⟩,w,hw⟩ := r
    change minimalPeriod shift w = v at hw
    subst v
    rfl

theorem count_by_period [Finite A] (n : ℕ) (hn : 0<n) :
    (Nat.card A)^n = ∑ r : ↥n.divisors,
      Nat.card {w : ℕ → A // minimalPeriod shift w = r.val} := by
  classical
  let (r : ↥n.divisors) : Finite {w : ℕ → A // minimalPeriod shift w = r.val} := by
    have pos := Nat.pos_of_mem_divisors r.property
    let : NeZero r.val := ⟨pos.ne'⟩
    exact Finite.of_equiv _ (exactEquiv (A:=A) pos)
  calc
    _ = Nat.card (Fin n → A) := by simp [Nat.card_fun]
    _ = Nat.card {w : ℕ → A // IsPeriodicPt shift n w} := Nat.card_congr (allEquiv hn)
    _ = _ := (Nat.card_congr (byPeriod n hn)).trans Nat.card_sigma

end CentralNecklace.Periods

namespace OMA.S_mo_257555

open Finset

/-- Number of primitive indexed words of length j+1 on an alphabet of k² letters. -/
def primitiveWords (k j : ℕ) : ℕ :=
  (univ.filter fun w : Fin (j+1) → Fin k × Fin k =>
    ∀ s : Fin (j+1), s ≠ 0 → ∃ i : Fin (j+1), w (i+s) ≠ w i).card

/-- Number of available colors for a part of size j+1. Rotation accounts
for the factor j+1, and translation of the alphabet accounts for k. -/
def colors (k j : ℕ) : ℕ := primitiveWords k j / ((j+1)*k)

/-- An unordered multiset of positive parts totaling n. Each multiplicity
is indexed by the part size and its color. The upper bound n on a
multiplicity follows automatically from total weight n. -/
def ColoredPartition (k n : ℕ) :=
  { a : (j : Fin n) → Fin (colors k j.val) → Fin (n+1) //
    ∑ j : Fin n, (j.val+1) * ∑ c : Fin (colors k j.val), (a j c).val = n }


end OMA.S_mo_257555


namespace CentralNecklace
open Finset OMA.S_mo_257555

/-- The word counts in the proposed statement agree with the exact period types. -/
private theorem primitive_card (k j : ℕ) : primitiveWords k j =
    Nat.card (Primitive (Fin k × Fin k) (Fin (j+1))) := by
  classical
  unfold primitiveWords Primitive
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext w
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h s same
    by_contra bad
    obtain ⟨i,ne⟩ := h s bad
    exact ne (same i)
  · intro h s hs
    by_contra! same
    exact hs (h s same)

private theorem word_divisor (k j : ℕ) (hk : 0<k) : (j+1)*k ∣ primitiveWords k j := by
  let : NeZero k := ⟨hk.ne'⟩
  let : IsAddCyclic (Fin (j+1)) := inferInstanceAs (IsAddCyclic (ZMod (j+1)))
  rw [primitive_card, Nat.mul_comm]
  have hd := Primitive.card_divisibility (A:=Fin k × Fin k) (C:=Fin (j+1)) k
    (by simp) (by
      intro a
      apply Prod.ext
      · simpa using (card_nsmul_eq_zero : Fintype.card (Fin k) • a.1 = 0)
      · simpa using (card_nsmul_eq_zero : Fintype.card (Fin k) • a.2 = 0))
  simpa using hd

private theorem exact_color (k : ℕ) (hk : 0<k) (d : ℕ) (hd : 0<d) :
    Nat.card {w : ℕ → Fin k × Fin k // Function.minimalPeriod Periods.shift w = d}
      = (d*k)*colors k (d-1) := by
  cases d with
  | zero => omega
  | succ j =>
    change _ = ((j+1)*k) * (primitiveWords k j / ((j+1)*k))
    rw [Nat.mul_div_cancel' (word_divisor k j hk), primitive_card]
    exact Nat.card_congr (Periods.exactEquiv (A:=Fin k × Fin k) hd).symm

/-- Divisor sum for the palette, including the actual finite word counts used
in the problem statement. -/
theorem palette_sum (k n : ℕ) (hk : 0<k) (hn : 0<n) :
    (∑ d : ↥n.divisors, d.val * colors k (d.val-1)) = k^(2*n-1) := by
  have h := Periods.count_by_period (A:=Fin k × Fin k) n hn
  simp only [Nat.card_prod,Nat.card_fin] at h
  simp_rw [fun (d : ↥n.divisors) => exact_color k hk d.val (Nat.pos_of_mem_divisors d.property)] at h
  apply Nat.eq_of_mul_eq_mul_left hk
  calc
    _ = ∑ d : ↥n.divisors, (d.val*k)*colors k (d.val-1) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ = (k*k)^n := h.symm
    _ = k*k^(2*n-1) := by rw [← sq,←pow_mul,←pow_succ', show 2*n-1+1=2*n by omega]

end CentralNecklace

namespace CentralNecklace.Bags
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def mass (wt v : I → ℕ) : ℕ := ∑ i, wt i*v i
def Bag (wt : I → ℕ) (n : ℕ) := {v : I → ℕ // mass wt v=n}

omit [DecidableEq I] in
lemma bound (wt v : I → ℕ) (pos : ∀ i, 0<wt i) (i : I) : v i ≤ mass wt v := calc
  _ ≤ wt i*v i := by simpa using Nat.mul_le_mul_right (v i) (pos i)
  _ ≤ _ := Finset.single_le_sum (s:=univ) (f:=fun j => wt j*v j) (by simp) (mem_univ i)

def boundedEquiv (wt : I → ℕ) (pos : ∀ i, 0<wt i) (n : ℕ) :
    Bag wt n ≃ {v : I → Fin (n+1) // ∑ i, wt i*(v i).val=n} where
  toFun v := ⟨fun i => ⟨v.val i,by have h := bound wt v.val pos i; rw [v.property] at h; omega⟩,v.property⟩
  invFun v := ⟨fun i => (v.val i).val,v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq I] in
lemma mass_add (wt a b : I → ℕ) : mass wt (a+b)=mass wt a+mass wt b := by
  simp [mass,mul_add,sum_add_distrib]

lemma mass_single (wt : I → ℕ) (i : I) (q : ℕ) : mass wt (Pi.single i q)=wt i*q := by
  classical
  unfold mass
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

omit [Fintype I] in
private lemma single_le {v : I → ℕ} {i : I} {q : ℕ} (h : q≤v i) :
    Pi.single i q ≤ v := by
  intro j
  by_cases same : j=i
  · subst j; simpa using h
  · simp [Pi.single_eq_of_ne same]

private lemma cancel_single {v : I → ℕ} {i : I} {q : ℕ} (h : q ≤ v i) :
    v - Pi.single i q + Pi.single i q = v :=
  funext fun j => Nat.sub_add_cancel (single_le h j)

def Marked (wt : I → ℕ) (n : ℕ) :=
  Σ v : Bag wt n, Σ i : I, Fin (wt i) × Fin (v.val i)

def Choice (wt : I → ℕ) (j : ℕ) := Σ i : {i : I // wt i ∣ j}, Fin (wt i.val)

def Removed (wt : I → ℕ) (n : ℕ) :=
  Σ t : Fin n, Choice wt (t.val+1) × Bag wt (n-(t.val+1))

def removeMark (wt : I → ℕ) (pos : ∀ i, 0<wt i) (n : ℕ) (z : Marked wt n) : Removed wt n := by
  obtain ⟨v,i,c,r⟩ := z
  let q := r.val+1
  let j := wt i*q
  have hp : 0<j := Nat.mul_pos (pos i) (Nat.succ_pos _)
  have hq : q≤v.val i := r.isLt
  have eq := congrArg (mass wt) (cancel_single hq)
  rw [mass_add,mass_single,v.property] at eq
  have hj : j≤n := by dsimp [j]; omega
  let t : Fin n := ⟨j-1,by omega⟩
  have ht : t.val+1 = j := by dsimp [t]; omega
  refine ⟨t, ⟨⟨i, by rw [ht]; exact dvd_mul_right _ _⟩,c⟩, ⟨v.val-Pi.single i q,?_⟩⟩
  rw [ht]
  dsimp [j]
  omega

def restoreMark (wt : I → ℕ) (pos : ∀ i, 0<wt i) (n : ℕ) (x : Removed wt n) : Marked wt n := by
  obtain ⟨t,⟨⟨i,div⟩,c⟩,v⟩ := x
  let j := t.val+1
  let q := j/wt i
  have prod : wt i*q=j := Nat.mul_div_cancel' div
  have qpos : 0<q := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) div) (pos i)
  let a := v.val + Pi.single i q
  have eq : mass wt a = n := by
    dsimp [a]; rw [mass_add,mass_single,prod,v.property]
    dsimp [j]; omega
  refine ⟨⟨a,eq⟩,i,c,⟨q-1,?_⟩⟩
  dsimp [a]
  simp only [Pi.single_eq_same]
  omega
omit [DecidableEq I] in
private theorem marked_ext {wt : I → ℕ} {n : ℕ} {a b : Marked wt n}
    (v : a.1.val = b.1.val) (i : a.2.1 = b.2.1)
    (c : a.2.2.1.val = b.2.2.1.val) (r : a.2.2.2.val = b.2.2.2.val) : a=b := by
  obtain ⟨⟨_,_⟩,_,⟨_,_⟩,⟨_,_⟩⟩ := a
  obtain ⟨⟨_,_⟩,_,⟨_,_⟩,⟨_,_⟩⟩ := b
  dsimp only at v i c r
  cases v; cases i; cases c; cases r; rfl

omit [DecidableEq I] in
private theorem removed_ext {wt : I → ℕ} {n : ℕ} {a b : Removed wt n}
    (t : a.1.val = b.1.val) (i : a.2.1.1.val = b.2.1.1.val)
    (c : a.2.1.2.val = b.2.1.2.val) (v : a.2.2.val = b.2.2.val) : a=b := by
  obtain ⟨⟨_,_⟩,⟨⟨_,_⟩,⟨_,_⟩⟩,⟨_,_⟩⟩ := a
  obtain ⟨⟨_,_⟩,⟨⟨_,_⟩,⟨_,_⟩⟩,⟨_,_⟩⟩ := b
  dsimp only at t i c v
  cases t; cases i; cases c; cases v; rfl

def markEquiv (wt : I → ℕ) (pos : ∀ i, 0<wt i) (n : ℕ) : Marked wt n ≃ Removed wt n where
  toFun := removeMark wt pos n
  invFun := restoreMark wt pos n
  left_inv := by
    rintro ⟨⟨v,hv⟩,i,c,r⟩
    have hp : 0 < wt i*(r.val+1) := Nat.mul_pos (pos i) (Nat.succ_pos r.val)
    have term : wt i*(r.val+1)-1+1 = wt i*(r.val+1) := by omega
    have div : wt i*(r.val+1)/wt i = r.val+1 := Nat.mul_div_cancel_left _ (pos i)
    have cut := cancel_single (v:=v) (i:=i) (q:=r.val+1) r.isLt
    apply marked_ext <;> dsimp only [removeMark,restoreMark] <;> simp only [term, div, Nat.add_sub_cancel, cut]
  right_inv := by
    rintro ⟨t,⟨⟨i,div⟩,c⟩,⟨v,hv⟩⟩
    have qpos : 0 < (t.val+1)/wt i := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) div) (pos i)
    have term : (t.val+1)/wt i -1+1 = (t.val+1)/wt i := by omega
    have prod := Nat.mul_div_cancel' div
    have cut (q : ℕ) : v + Pi.single i q - Pi.single i q = v := funext fun j => Nat.add_sub_cancel _ _
    apply removed_ext <;> dsimp only [removeMark,restoreMark] <;> simp only [term, prod, Nat.add_sub_cancel, cut]

theorem zero_count (wt : I → ℕ) (pos : ∀ i, 0<wt i) : Nat.card (Bag wt 0) = 1 := by
  let : Unique (Bag wt 0) :=
    { default := ⟨0,by simp [mass]⟩
      uniq := fun v => Subtype.ext (by
        funext i
        have h := bound wt v.val pos i
        rw [v.property] at h
        exact Nat.eq_zero_of_le_zero h) }
  exact Nat.card_unique

theorem mark_count (wt : I → ℕ) (pos : ∀ i, 0<wt i) (n : ℕ) :
    n * Nat.card (Bag wt n) = ∑ t : Fin n,
      Nat.card (Choice wt (t.val+1))*Nat.card (Bag wt (n-(t.val+1))) := by
  classical
  let (m : ℕ) : Finite (Bag wt m) := Finite.of_equiv _ (boundedEquiv wt pos m).symm
  let (m : ℕ) : Fintype (Bag wt m) := Fintype.ofFinite _
  let (j : ℕ) : Fintype (Choice wt j) := by unfold Choice; infer_instance
  calc
    _ = ∑ _v : Bag wt n, n := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]
    _ = ∑ v : Bag wt n, ∑ i, wt i * v.val i := sum_congr rfl fun v _ => v.property.symm
    _ = Nat.card (Marked wt n) := by simp only [Marked,Nat.card_sigma,Nat.card_prod,Nat.card_fin]
    _ = Nat.card (Removed wt n) := Nat.card_congr (markEquiv wt pos n)
    _ = _ := by simp only [Removed,Nat.card_sigma,Nat.card_prod]

end CentralNecklace.Bags


namespace CentralNecklace
open Finset OMA.S_mo_257555 Bags

private abbrev Part (k N : ℕ) := Σ j : Fin N, Fin (colors k j.val)
private def weight {k N : ℕ} (i : Part k N) := i.1.val+1

private def modelEquiv (k N : ℕ) : Bag (@weight k N) N ≃ ColoredPartition k N :=
  (boundedEquiv _ (fun _ => Nat.succ_pos _) _).trans
  { toFun := fun v => ⟨fun j c => v.val ⟨j,c⟩,by
      have h := v.property
      rw [Fintype.sum_sigma] at h
      simpa [weight,Finset.mul_sum] using h⟩
    invFun := fun v => ⟨fun i => v.val i.1 i.2,by
      rw [Fintype.sum_sigma]
      simpa [weight,Finset.mul_sum] using v.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem count_choices (k N t : ℕ) (hk : 0<k) (ht : 0<t) (hN : t≤N) :
    Nat.card (Choice (@weight k N) t) = k^(2*t-1) := by
  classical
  rw [← palette_sum k t hk ht, sum_coe_sort t.divisors (fun d => d*colors k (d-1))]
  unfold Choice
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  have sub : (univ : Finset {i : Part k N // weight i ∣ t}) =
      (univ : Finset (Part k N)).subtype (fun i => weight i ∣ t) := by ext; simp
  rw [sub, sum_subtype_eq_sum_filter, sum_filter, Fintype.sum_sigma]
  change (∑ j : Fin N, ∑ _c : Fin (colors k j.val), if j.val+1 ∣ t then j.val+1 else 0) = _
  have inner (j : Fin N) :
      (∑ _c : Fin (colors k j.val), if j.val+1 ∣ t then j.val+1 else 0) =
      if j.val+1 ∣ t then (j.val+1)*colors k j.val else 0 := by
    split_ifs <;> simp [Nat.mul_comm]
  simp_rw [inner]
  rw [← sum_filter]
  apply sum_bij (fun (j : Fin N) _ => j.val+1)
  · intro j hj; exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hj).2,ht.ne'⟩
  · intro a _ b _ h; exact Fin.ext (by omega)
  · intro d hd
    have dp := Nat.pos_of_mem_divisors hd
    have dle := Nat.le_of_dvd ht (Nat.mem_divisors.mp hd).1
    let i : Fin N := ⟨d-1,by omega⟩
    have eq : i.val+1=d := by dsimp [i]; omega
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
    rw [eq]; exact (Nat.mem_divisors.mp hd).1
  · intro j _; simp

private theorem bounded_count (k N : ℕ) (P : ℕ → ℕ) (base : P 0 = 1)
    (mark : ∀ n, n<N → (n+1)*P (n+1) = ∑ i ∈ range (n+1), k^(2*i+1)*P (n-i))
    (n : ℕ) (hn : n≤N) : n.factorial * P n = k^n * ∏ m ∈ range n, (1+k*m) := by
  have step (m : ℕ) (hm : m<N) : (m+1)*P (m+1) = k*(1+k*m)*P m := by
    cases m with
    | zero => simpa using mark 0 hm
    | succ m =>
      rw [mark _ hm, Finset.sum_range_succ', show 2*0+1=1 by decide, pow_one, Nat.sub_zero]
      have shift : ∀ i ∈ range (m+1),
          k^(2*(i+1)+1)*P (m+1-(i+1)) = k^2*(k^(2*i+1)*P (m-i)) := by
        intro i _
        rw [show 2*(i+1)+1=2+(2*i+1) by omega,pow_add,Nat.add_sub_add_right]
        ring
      rw [sum_congr rfl shift, ← mul_sum, ← mark m (by omega)]
      ring
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [Nat.factorial_succ,pow_succ,prod_range_succ]
    calc
      _ = n.factorial*((n+1)*P (n+1)) := by ring
      _ = k*(1+k*n)*(n.factorial*P n) := by rw [step n (by omega)]; ring
      _ = _ := by rw [ih (by omega)]; ring

theorem central_necklace_count (k N : ℕ) (hk : 0<k) :
    N.factorial * Nat.card (ColoredPartition k N) = k^N * ∏ m ∈ range N, (1+k*m) := by
  let P (j : ℕ) := Nat.card (Bag (@weight k N) j)
  have pos (i : Part k N) : 0 < weight i := Nat.succ_pos _
  have base : P 0 = 1 := zero_count _ pos
  have mark (n : ℕ) (hn : n<N) :
      (n+1)*P (n+1) = ∑ i ∈ range (n+1), k^(2*i+1)*P (n-i) := by
    have r := mark_count _ pos (n+1)
    change (n+1)*P (n+1) = ∑ t : Fin (n+1), Nat.card (Choice (@weight k N) (t.val+1)) *
      P (n+1-(t.val+1)) at r
    rw [r, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro t _
    rw [count_choices k N (t.val+1) hk (by omega) (by have := t.isLt; omega),
      Nat.add_sub_add_right, show 2*(t.val+1)-1=2*t.val+1 by omega]
  rw [← Nat.card_congr (modelEquiv k N)]
  exact bounded_count k N P base mark N le_rfl
end CentralNecklace

example : ∀ k n : ℕ, 0 < k → n.factorial * Nat.card (OMA.S_mo_257555.ColoredPartition k n) =
    k^n * ∏ m ∈ Finset.range n, (1+k*m) := CentralNecklace.central_necklace_count

#print axioms CentralNecklace.central_necklace_count
