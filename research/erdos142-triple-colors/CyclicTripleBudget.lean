import Mathlib

/-! Explicit periodic colors for exception budgets of three-term progressions. -/
namespace CyclicTripleBudget
open Finset

def good (m q : ℕ) (c : ZMod m → Fin q) : Prop :=
  ∀ x d : ZMod m, c x = c (x+d) → c (x+d) = c (x+2*d) → d=0

def color {m q : ℕ} (c : ZMod m → Fin q) (h x : ℕ) : Fin q := c ((x/h : ℕ) : ZMod m)

theorem scaled {m q h x t : ℕ} {c : ZMod m → Fin q} (pat : good m q c)
    (positive : 0<h) (div : h∣t) (first : color c h x=color c h (x+t))
    (last : color c h (x+t)=color c h (x+2*t)) : h*m∣t := by
  obtain ⟨s,rfl⟩ := div
  have a : (x+h*s)/h=x/h+s := Nat.add_mul_div_left x s positive
  have b : (x+2*(h*s))/h=x/h+2*s := by
    rw [show 2*(h*s)=h*(2*s) by ring]
    exact Nat.add_mul_div_left x (2*s) positive
  simp only [color,a,b,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at first last
  exact Nat.mul_dvd_mul_left h ((ZMod.natCast_eq_zero_iff s m).mp (pat _ _ first last))

def triples (A : Finset ℕ) (N : ℕ) :=
  (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)

def residual (A : Finset ℕ) (N h m : ℕ) :=
  (triples A N).filter (fun p => ¬h∣p.2 ∨ h*m∣p.2)

def Witness (A : Finset ℕ) (N K : ℕ) : Prop :=
  ∃ B⊆A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ×ℕ)),
    (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
      c a=c (a+t) → c (a+t)=c (a+2*t) → (a,t)∈E) ∧
    A.card^3*q^2*(B.card+E.card) ≤ K*N*B.card^3

theorem witness {m q N h L : ℕ} {A : Finset ℕ} {c : ZMod m → Fin q}
    (pat : good m q c) (positive : 0<h) (nonempty : A.Nonempty) (range : A⊆Icc 1 N)
    (few : (residual A N h m).card ≤ L*N) : Witness A N (q^2*(1+L)) := by
  classical
  refine ⟨A,Subset.rfl,nonempty,q,color c h,residual A N h m,?_,?_⟩
  · intro a t ht a0 a1 a2 same other
    have lim := (mem_Icc.mp (range a2)).2
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨a0,mem_Icc.mpr ⟨ht,by omega⟩⟩,a1,a2⟩,?_⟩
    by_cases step : h∣t
    · exact Or.inr (scaled pat positive step same other)
    · exact Or.inl step
  · have size : A.card≤N := (card_le_card range).trans (by simp)
    have combined := Nat.add_le_add size few
    calc A.card^3*q^2*(A.card+(residual A N h m).card) ≤ A.card^3*q^2*(N+L*N) :=
           Nat.mul_le_mul_left _ combined
         _ = _ := by ring

#print axioms scaled
#print axioms witness
end CyclicTripleBudget
