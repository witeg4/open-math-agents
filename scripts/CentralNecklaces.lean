import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Orbit divisibility and the coefficient recurrence for k-central binomial necklaces

The companion exposition is in CentralNecklaces.md.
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

#print axioms CentralNecklace.orbit_multiple
#print axioms CentralNecklace.factorial_count

#print axioms CentralNecklace.symmetry_order_dvd

#print axioms CentralNecklace.Primitive.card_divisibility
