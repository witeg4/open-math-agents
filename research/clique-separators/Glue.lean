import Palette

/-! Gluing ordinary vertex colorings across a finite clique. -/
namespace CliqueSeparators
open SimpleGraph

theorem glueCompatible {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ} (A B : Set V)
    (cover : ∀ v, v ∈ A ∨ v ∈ B)
    (edges : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (a : (G.induce A).Coloring (Fin n)) (b : (G.induce B).Coloring (Fin n))
    (same : ∀ x y : ↥(A ∩ B),
      b ⟨x.val,x.property.2⟩ = b ⟨y.val,y.property.2⟩ ↔
      a ⟨x.val,x.property.1⟩ = a ⟨y.val,y.property.1⟩) :
    G.Colorable n := by
  classical
  obtain ⟨σ,agree⟩ := palette _ _ same
  let color (v : V) := if h : v ∈ A then a ⟨v,h⟩ else σ (b ⟨v,(cover v).resolve_left h⟩)
  have onA (v : V) (h : v ∈ A) : color v = a ⟨v,h⟩ := by simp [color,h]
  have onB (v : V) (h : v ∈ B) : color v = σ (b ⟨v,h⟩) := by
    by_cases h' : v ∈ A
    · exact (onA v h').trans (agree ⟨v,h',h⟩).symm
    · simp [color,h']
  refine ⟨Coloring.mk color fun {u v} huv => ?_⟩
  rcases edges u v huv with ⟨hu,hv⟩|⟨hu,hv⟩
  · rw [onA u hu,onA v hv]
    exact a.valid (show (G.induce A).Adj ⟨u,hu⟩ ⟨v,hv⟩ from huv)
  · rw [onB u hu,onB v hv]
    exact σ.injective.ne (b.valid (show (G.induce B).Adj ⟨u,hu⟩ ⟨v,hv⟩ from huv))

theorem glue {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ} (A B : Set V)
    (cover : ∀ v, v ∈ A ∨ v ∈ B)
    (edges : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (clique : G.IsClique (A ∩ B))
    (ha : (G.induce A).Colorable n) (hb : (G.induce B).Colorable n) :
    G.Colorable n := by
  classical
  obtain ⟨a⟩ := ha
  obtain ⟨b⟩ := hb
  let f (v : ↥(A ∩ B)) := b ⟨v.val,v.property.2⟩
  let g (v : ↥(A ∩ B)) := a ⟨v.val,v.property.1⟩
  have hf : Function.Injective f := by
    intro x y he
    by_contra h
    exact (b.valid (show (G.induce B).Adj ⟨x.val,x.property.2⟩ ⟨y.val,y.property.2⟩ from
      clique x.property y.property (fun e => h (Subtype.ext e)))) he
  have hg : Function.Injective g := by
    intro x y he
    by_contra h
    exact (a.valid (show (G.induce A).Adj ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩ from
      clique x.property y.property (fun e => h (Subtype.ext e)))) he
  apply glueCompatible A B cover edges a b
  intro x y
  exact hf.eq_iff.trans hg.eq_iff.symm

/-- On a clique with one missing edge, the colors on that pair suffice to test gluing. -/
theorem glueAlmostClique {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ} (A B : Set V)
    (cover : ∀ v, v ∈ A ∨ v ∈ B)
    (edges : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (p q : ↥(A ∩ B))
    (gap : ∀ x y : ↥(A ∩ B), x ≠ y → ¬ G.Adj x.val y.val →
      (x=p ∧ y=q) ∨ (x=q ∧ y=p))
    (a : (G.induce A).Coloring (Fin n)) (b : (G.induce B).Coloring (Fin n))
    (compat : b ⟨p.val,p.property.2⟩ = b ⟨q.val,q.property.2⟩ ↔
      a ⟨p.val,p.property.1⟩ = a ⟨q.val,q.property.1⟩) :
    G.Colorable n := by
  let left : (G.induce (A ∩ B)).Coloring (Fin n) :=
    Coloring.mk (fun x => a ⟨x.val,x.property.1⟩) (fun {x y} h =>
      a.valid (show (G.induce A).Adj ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩ from h))
  let right : (G.induce (A ∩ B)).Coloring (Fin n) :=
    Coloring.mk (fun x => b ⟨x.val,x.property.2⟩) (fun {x y} h =>
      b.valid (show (G.induce B).Adj ⟨x.val,x.property.2⟩ ⟨y.val,y.property.2⟩ from h))
  exact glueCompatible A B cover edges a b
    (almostClique_agree (G.induce (A ∩ B)) p q gap right left compat)

theorem critical_no_clique_separator {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ}
    (critical : ∀ v : V, (G.induce {u : V | u ≠ v}).Colorable n) (bad : ¬ G.Colorable n)
    (A B : Set V) (a : V) (ha : a ∉ A) (b : V) (hb : b ∉ B)
    (cover : ∀ v, v ∈ A ∨ v ∈ B)
    (edges : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) :
    ¬ G.IsClique (A ∩ B) := by
  intro clique
  have restrict (S : Set V) (v : V) (hv : v ∉ S) : (G.induce S).Colorable n := by
    obtain ⟨c⟩ := critical v
    let toDel (u : S) : {x : V | x ≠ v} := ⟨u.val,fun e => hv (e ▸ u.property)⟩
    exact ⟨Coloring.mk (fun u => c (toDel u)) (fun {x y} h =>
      c.valid (show (G.induce {u : V | u ≠ v}).Adj (toDel x) (toDel y) from h))⟩
  exact bad (glue A B cover edges clique (restrict A a ha) (restrict B b hb))

#print axioms critical_no_clique_separator
#print axioms glueAlmostClique
end CliqueSeparators
