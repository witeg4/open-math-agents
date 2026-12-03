import Mathlib

/-! A finite palette can be relabeled exactly when its two equality patterns agree. -/
namespace CliqueSeparators

theorem palette {S C : Type*} [Finite S] (f g : S → C)
    (same : ∀ x y, f x = f y ↔ g x = g y) : ∃ σ : Equiv.Perm C, ∀ x, σ (f x) = g x := by
  classical
  let rep (v : Set.range f) := Classical.choose v.property
  have repEq (v : Set.range f) : f (rep v) = v.val := Classical.choose_spec v.property
  let target (v : Set.range f) := g (rep v)
  have hinj : Function.Injective target := by
    intro x y he
    exact Subtype.ext ((repEq x).symm.trans (((same _ _).mpr he).trans (repEq y)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val target Subtype.val_injective hinj
  refine ⟨σ,fun x => (hσ ⟨f x,⟨x,rfl⟩⟩).trans ?_⟩
  exact (same _ _).mp (repEq ⟨f x,⟨x,rfl⟩⟩)

theorem almostClique_agree {S C : Type*} (G : SimpleGraph S) (p q : S)
    (adj : ∀ x y, x ≠ y → ¬ G.Adj x y → (x=p ∧ y=q) ∨ (x=q ∧ y=p))
    (a b : G.Coloring C) (compat : a p = a q ↔ b p = b q) :
    ∀ x y, a x = a y ↔ b x = b y := by
  intro x y
  by_cases e : x=y
  · subst y; simp
  by_cases edge : G.Adj x y
  · simp [a.valid edge,b.valid edge]
  rcases adj x y e edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact compat
  · simpa only [eq_comm] using compat

#print axioms palette
#print axioms almostClique_agree
end CliqueSeparators
