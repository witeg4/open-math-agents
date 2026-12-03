import Mathlib

namespace PrimePairFourier
open Finset
open scoped Classical

/-- A frequency of period `q` can be evaluated on the smaller cyclic group. -/
theorem scale_character (q d : ℕ) [NeZero q] [NeZero (q*d)] (hd : d ≠ 0) (t : ℕ) :
    ZMod.stdAddChar ((d*t : ℕ) : ZMod (q*d)) = ZMod.stdAddChar (t : ZMod q) := by
  have root (m : ℕ) [NeZero m] (j : ℕ) : ZMod.stdAddChar (j : ZMod m) =
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) := by
    simpa using ZMod.stdAddChar_coe (N := m) (j : ℤ)
  rw [root, root]
  congr 1
  push_cast
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  field_simp

/-- The full block of q rational frequencies contributes an exact integer mass. -/
theorem rational_frequency_mass (q d : ℕ) [NeZero q] [NeZero (q*d)] (hd : d ≠ 0)
    (A B : Finset ℕ) :
    (∑ r : ZMod q,
      (∑ x ∈ A, ZMod.stdAddChar ((d*(r.val*x) : ℕ) : ZMod (q*d))) *
      (∑ y ∈ B, ZMod.stdAddChar ((d*(r.val*y) : ℕ) : ZMod (q*d)))) =
    (q : ℂ) * (((A ×ˢ B).filter (fun z => q ∣ z.1+z.2)).card : ℂ) := by
  simp_rw [scale_character q d hd, Nat.cast_mul, ZMod.natCast_zmod_val]
  have expand (r : ZMod q) :
      (∑ x ∈ A, ZMod.stdAddChar (r*(x : ZMod q))) *
      (∑ y ∈ B, ZMod.stdAddChar (r*(y : ZMod q))) =
      ∑ z ∈ A ×ˢ B, ZMod.stdAddChar (r*((z.1+z.2 : ℕ) : ZMod q)) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_mul, Finset.mul_sum, Nat.cast_add, mul_add, AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card,
    ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_ite, Nat.cast_zero]
  rw [← Finset.sum_filter]
  simp [mul_comm]

/-- The selected frequencies are distinct and actually belong to the desk's major arcs. -/
theorem block_in_major (q d K : ℕ) [NeZero q] [NeZero (q*d)] (hd : 0 < d) (hq : q ≤ K) :
    let freq := fun r : ZMod q => ((d*r.val : ℕ) : ZMod (q*d))
    Function.Injective freq ∧ ∀ r, ∃ t ∈ Finset.Icc 1 K, ∃ a ∈ Finset.range (t+1),
      Nat.dist (t*(freq r).val) (a*(q*d)) ≤ K := by
  have val (r : ZMod q) : (((d*r.val : ℕ) : ZMod (q*d))).val = d*r.val := by
    apply ZMod.val_natCast_of_lt
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left r.val_lt hd
  constructor
  · intro r s h
    have he := congrArg ZMod.val h
    change (((d*r.val : ℕ) : ZMod (q*d))).val = (((d*s.val : ℕ) : ZMod (q*d))).val at he
    rw [val, val] at he
    exact ZMod.val_injective q (Nat.eq_of_mul_eq_mul_left hd he)
  · intro r
    refine ⟨q, Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (NeZero.ne q), hq⟩,
      r.val, Finset.mem_range.mpr (by have := r.val_lt; omega), ?_⟩
    change Nat.dist (q * (((d*r.val : ℕ) : ZMod (q*d))).val) (r.val*(q*d)) ≤ K
    rw [val, show q*(d*r.val) = r.val*(q*d) by ring]
    simp

end PrimePairFourier
