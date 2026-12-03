import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.EdgeColouring

/-! Integer-rounded vertex deletion for the monochromatic eight-cycle problem. -/

open SimpleGraph Finset
open scoped SimpleGraph

namespace EightCycle

/-- Average the edge counts of all vertex-deleted graphs, retaining integer rounding
at each separate order. -/
theorem lift_bound {V : Type*} (F : SimpleGraph V) {n u b : ℕ} (hn : 1 ≤ n)
    (hu : extremalNumber n F ≤ u) (gap : (n+1)*u < (n-1)*(b+1)) :
    extremalNumber (n+1) F ≤ b := by
  classical
  rw [← Fintype.card_fin (n+1),extremalNumber_le_iff]
  intro G inst hfree
  let m := G.edgeFinset.card
  have one (v : Fin (n+1)) : m ≤ u + G.degree v := by
    have h := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hfree v
    rw [G.card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel] at h
    change m - G.degree v ≤ _ at h
    omega
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => one v)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib,SimpleGraph.sum_degrees_eq_twice_card_edges] at all
  change (n+1)*m ≤ (n+1)*u+2*m at all
  have expand : (n+1)*m = (n-1)*m+2*m := by
    rw [← Nat.add_mul, show n-1+2 = n+1 by omega]
  rw [expand] at all
  change m ≤ b
  by_contra! h
  have hmul := Nat.mul_le_mul_left (n-1) (show b + 1 ≤ m by omega)
  omega

/-- Nine ordered applications exploit the rounding at each step. -/
theorem twenty_to_twentynine {V : Type*} (F : SimpleGraph V) (h20 : extremalNumber 20 F ≤ 66) :
    extremalNumber 29 F ≤ 135 := by
  have h21 : extremalNumber 21 F ≤ 72 := lift_bound F (by decide) h20 (by decide)
  have h22 : extremalNumber 22 F ≤ 79 := lift_bound F (by decide) h21 (by decide)
  have h23 : extremalNumber 23 F ≤ 86 := lift_bound F (by decide) h22 (by decide)
  have h24 : extremalNumber 24 F ≤ 93 := lift_bound F (by decide) h23 (by decide)
  have h25 : extremalNumber 25 F ≤ 101 := lift_bound F (by decide) h24 (by decide)
  have h26 : extremalNumber 26 F ≤ 109 := lift_bound F (by decide) h25 (by decide)
  have h27 : extremalNumber 27 F ≤ 117 := lift_bound F (by decide) h26 (by decide)
  have h28 : extremalNumber 28 F ≤ 126 := lift_bound F (by decide) h27 (by decide)
  exact lift_bound F (by decide) h28 (by decide)

/-- Three colours cover all 406 edges, so at least one class has 136 edges. -/
theorem dense_colour (c : Fin 3 → SimpleGraph (Fin 29)) (hc : (⊤ : SimpleGraph (Fin 29)).IsEdgeColouring c) :
    ∃ i, 136 ≤ (c i).edgeSet.ncard := by
  classical
  have cover : (⊤ : SimpleGraph (Fin 29)).edgeFinset ⊆
      Finset.univ.biUnion (fun i => (c i).edgeFinset) := by
    intro e he
    obtain ⟨v,w⟩ := e
    have htop : (⊤ : SimpleGraph (Fin 29)).Adj v w := by simpa using he
    rw [hc.1, SimpleGraph.iSup_adj] at htop
    obtain ⟨i,hi⟩ := htop
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simpa using hi⟩
  have total := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at total
  have num : Nat.choose 29 2 = 406 := by decide
  rw [num] at total
  by_contra! h
  have each (i : Fin 3) : (c i).edgeFinset.card ≤ 135 := by
    have z := h i
    simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using (show (c i).edgeSet.ncard ≤ 135 by omega)
  have := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  simp at this
  omega

/-- A single-colour 20-vertex extremal bound entails the full assigned Ramsey step. -/
theorem ramsey_of_twenty (h20 : extremalNumber 20 (cycleGraph 8) ≤ 66)
    (c : Fin 3 → SimpleGraph (Fin 29)) (hc : (⊤ : SimpleGraph (Fin 29)).IsEdgeColouring c) :
    ∃ i, cycleGraph 8 ⊑ c i := by
  classical
  obtain ⟨i,hi⟩ := dense_colour c hc
  have high := twenty_to_twentynine _ h20
  refine ⟨i, IsContained.of_extremalNumber_lt_card_edgeFinset ?_⟩
  rw [Fintype.card_fin]
  rw [Set.ncard_eq_toFinset_card'] at hi
  change 136 ≤ (c i).edgeFinset.card at hi
  omega

end EightCycle
