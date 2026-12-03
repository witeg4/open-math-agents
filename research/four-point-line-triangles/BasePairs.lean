import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib

namespace FourPointLineTriangles
open EuclideanGeometry Finset
open scoped Classical

/-- At most two points outside B can lie on any line spanned by a pair in B. -/
theorem pair_capacity {T B : Finset ℝ²} (hB : B ⊆ T)
    (noFive : NonCollinearFor 5 (T : Set ℝ²)) {u : Finset ℝ²} (hu : u ∈ B.powersetCard 2) :
    ((T \ B).filter fun p => p ∈ affineSpan ℝ (u : Set ℝ²)).card ≤ 2 := by
  obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hu
  by_contra! h
  obtain ⟨w, hw, hw3⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
  have dis : Disjoint u w := Finset.disjoint_left.mpr fun p hp hpw =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hw hpw)).1).2 (sub hp)
  have sz : (u ∪ w).card = 5 := by rw [Finset.card_union_of_disjoint dis, card, hw3]
  have inside : (↑(u ∪ w) : Set ℝ²) ⊆ T := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact hB (sub h)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hw h)).1).1
  apply noFive _ inside (Finset.finite_toSet _) (by rw [Set.ncard_coe_finset]; exact sz)
  have lineSub : (↑(u ∪ w) : Set ℝ²) ⊆ affineSpan ℝ (u : Set ℝ²) := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact subset_affineSpan ℝ _ h
    · exact (Finset.mem_filter.mp (hw h)).2
  apply Collinear.subset lineSub
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp card
  rw [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
  change Collinear ℝ (↑({a,b} : Finset ℝ²) : Set ℝ²)
  simpa only [Finset.coe_insert, Finset.coe_singleton] using collinear_pair ℝ a b

/-- Two distinct base secants at every outside point force an explicit size bound. -/
theorem base_pair_budget {T B : Finset ℝ²} (hB : B ⊆ T)
    (noFive : NonCollinearFor 5 (T : Set ℝ²))
    (witness : ∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) :
    T.card-B.card ≤ B.card.choose 2 := by
  let rel := fun (p : ℝ²) (u : Finset ℝ²) => p ∈ affineSpan ℝ (u : Set ℝ²)
  have above (p : ℝ²) (hp : p ∈ T \ B) : 2 ≤ ((B.powersetCard 2).bipartiteAbove rel p).card := by
    obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hne,hp1,hp2⟩ := witness p hp
    have mem (x y : ℝ²) (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) (hon : p ∈ line[ℝ,x,y]) :
        ({x,y} : Finset ℝ²) ∈ (B.powersetCard 2).bipartiteAbove rel p := by
      apply (Finset.mem_bipartiteAbove rel).mpr
      have sub : ({x,y} : Finset ℝ²) ⊆ B := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact ⟨Finset.mem_powersetCard.mpr ⟨sub, by simp [hxy]⟩, by simpa [rel] using hon⟩
    have neq : ({a,b} : Finset ℝ²) ≠ {c,d} := by
      intro eq
      apply hne
      simpa using congrArg (fun u : Finset ℝ² => affineSpan ℝ (u : Set ℝ²)) eq
    exact Finset.one_lt_card.mpr ⟨_,mem a b ha hb hab hp1,_,mem c d hc hd hcd hp2,neq⟩
  have below (u : Finset ℝ²) (hu : u ∈ B.powersetCard 2) :
      ((T \ B).bipartiteBelow rel u).card ≤ 2 := pair_capacity hB noFive hu
  have h := Finset.card_mul_le_card_mul rel above below
  rw [Finset.card_sdiff_of_subset hB, Finset.card_powersetCard] at h
  omega

theorem base_small_absurd {n b : ℕ} (size : 2 ≤ n) (sub : b ≤ n) (small : b^2 ≤ n)
    (capacity : n-b ≤ b.choose 2) : False := by
  rw [Nat.choose_two_right] at capacity
  have doubled : 2*(n-b) ≤ b*(b-1) := by omega
  have restore := Nat.sub_add_cancel sub
  cases b with
  | zero => simp_all
  | succ k =>
    have hb : (k+1)-1 = k := by omega
    change 2*(n-(k+1)) ≤ (k+1)*((k+1)-1) at doubled
    rw [hb] at doubled
    have bound : n ≤ k+1 := by nlinarith
    have eq : n=k+1 := by omega
    have two : 2*n ≤ n*n := Nat.mul_le_mul_right n size
    rw [← eq] at small
    nlinarith

/-- The witness condition is impossible for a base set of size at most √|T|. -/
theorem no_small_base {T B : Finset ℝ²} (size : 2 ≤ T.card) (hB : B ⊆ T)
    (small : B.card^2 ≤ T.card) (noFive : NonCollinearFor 5 (T : Set ℝ²))
    (witness : ∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) : False :=
  base_small_absurd size (Finset.card_le_card hB) small (base_pair_budget hB noFive witness)

end FourPointLineTriangles
