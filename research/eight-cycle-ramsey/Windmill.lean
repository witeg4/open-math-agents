import Mathlib

/-! A nineteen-vertex obstruction to pushing the edge-density argument down one more order. -/

open SimpleGraph
open scoped SimpleGraph

namespace EightCycle

/-- Three 7-cliques with common vertex 18 and otherwise disjoint vertices. -/
def windmill : SimpleGraph (Fin 19) where
  Adj x y := x ≠ y ∧ (x = 18 ∨ y = 18 ∨ x.val/6 = y.val/6)
  symm := ⟨by
    rintro x y ⟨hne,h | h | h⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h)⟩
    · exact ⟨hne.symm, Or.inl h⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel windmill.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x = 18 ∨ y = 18 ∨ x.val/6 = y.val/6)))

/-- The three cliques contribute 21 distinct edges each. -/
theorem windmill_edges : windmill.edgeFinset.card = 63 := by
  have sum : ∑ v : Fin 19, windmill.degree v = 126 := by decide
  have eqn := windmill.sum_degrees_eq_twice_card_edges
  omega

/-- Seven consecutive vertices of a putative 8-cycle miss the common vertex. They
must all be in one six-vertex branch. -/
theorem windmill_free : (cycleGraph 8).Free windmill := by
  rintro ⟨f⟩
  obtain ⟨a,ha⟩ : ∃ a : Fin 8, ∀ i, i ≠ a → f i ≠ 18 := by
    by_cases h : ∃ i, f i = 18
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun i hi h => hi (f.injective (h.trans ha.symm))⟩
    · push Not at h
      exact ⟨0,fun i _ => h i⟩
  let loc (i : Fin 7) : Fin 8 := a + 1 + i.castSucc
  have miss (i : Fin 7) : f (loc i) ≠ 18 := ha _ ((by decide :
    ∀ a : Fin 8, ∀ i : Fin 7, a+1+i.castSucc ≠ a) a i)
  have link (j : Fin 6) : (f (loc j.castSucc)).val/6 = (f (loc j.succ)).val/6 := by
    have e := f.toHom.map_adj ((by decide : ∀ a : Fin 8, ∀ j : Fin 6,
      (cycleGraph 8).Adj (a+1+j.castSucc.castSucc) (a+1+j.succ.castSucc)) a j)
    change _ ∧ (_ ∨ _ ∨ _) at e
    exact (e.2.resolve_left (miss j.castSucc)).resolve_left (miss j.succ)
  have same (i : Fin 7) : (f (loc i)).val/6 = (f (loc 0)).val/6 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (link i).symm.trans ih
  let slot (i : Fin 7) : Fin 6 := ⟨(f (loc i)).val % 6, Nat.mod_lt _ (by decide)⟩
  have inject : Function.Injective slot := by
    intro i j h
    have modEq := congrArg Fin.val h
    change (f (loc i)).val % 6 = (f (loc j)).val % 6 at modEq
    have divEq := (same i).trans (same j).symm
    have valEq : (f (loc i)).val = (f (loc j)).val := by omega
    have left := f.injective (Fin.ext valEq)
    change a+1+i.castSucc = a+1+j.castSucc at left
    have eqCast : i.castSucc = j.castSucc := add_left_cancel left
    exact Fin.ext (congrArg (fun z : Fin 8 => z.val) eqCast)
  have impossible := Fintype.card_le_of_injective slot inject
  simp at impossible

end EightCycle
