import FormalConjecturesForMathlib.Geometry.Metric
import Mathlib
open Finset EuclideanGeometry
open scoped Classical
namespace GuthCover
abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma line_fibre (L : Set Plane) (hL : Collinear ℝ L) (A : Finset Plane)
    (s : Sphere Plane) :
    (A.filter (fun p => p∈L ∧ p∈s)).card ≤ 2 := by
  by_contra! bad
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp bad
  obtain ⟨haL,has⟩ := (mem_filter.mp ha).2
  obtain ⟨hbL,hbs⟩ := (mem_filter.mp hb).2
  obtain ⟨hcL,hcs⟩ := (mem_filter.mp hc).2
  have ind := s.cospherical.affineIndependent_of_mem_of_ne has hbs hcs hab hac hbc
  exact (affineIndependent_iff_not_collinear_set.mp ind) (hL.subset (by
    simp [Set.insert_subset_iff, haL,hbL,hcL]))

private lemma circle_fibre (A : Finset Plane) (s t : Sphere Plane) (hne : s.center ≠ t.center) :
    (A.filter (fun p => p∈s ∧ p∈t)).card ≤ 2 := by
  by_contra! bad
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp bad
  obtain ⟨ha₁,ha₂⟩ := (mem_filter.mp ha).2
  obtain ⟨hb₁,hb₂⟩ := (mem_filter.mp hb).2
  obtain ⟨hc₁,hc₂⟩ := (mem_filter.mp hc).2
  have eq := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (by simp : Module.finrank ℝ Plane=2) (fun h => hne (congrArg Sphere.center h)) hab
    ha₁ hb₁ hc₁ ha₂ hb₂ hc₂
  exact eq.elim hac.symm hbc.symm

/-- For N points covered by m lines and circles, a point distinct from all
covering circle centers determines at least (N−1)/(2m) different positive
distances. Such a point exists when the cover uses fewer than N circles. -/
theorem pinned_distances (A : Finset Plane) (L : Finset (Set Plane)) (S : Finset (Sphere Plane))
    (lines : ∀ l ∈ L, Collinear ℝ l)
    (cover : ∀ a ∈ A, (∃ l ∈ L, a∈l) ∨ (∃ s ∈ S, a∈s))
    (few : S.card < A.card) :
    ∃ p ∈ A, A.card-1 ≤ 2*(L.card+S.card)*((A.erase p).image (dist p)).card := by
  classical
  obtain ⟨p,hp,hout⟩ : ∃ p∈A, p∉S.image Sphere.center := by
    by_contra! h
    have hn := (card_le_card h).trans (card_image_le (s:=S) (f:=Sphere.center))
    omega
  refine ⟨p,hp,?_⟩
  let B := A.erase p
  let D := B.image (dist p)
  have bound (d : ℝ) : (B.filter (fun x => dist p x = d)).card ≤ 2*(L.card+S.card) := by
    let t : Sphere Plane := ⟨p,d⟩
    let f (l : Set Plane) := B.filter (fun x => x∈l ∧ x∈t)
    let g (s : Sphere Plane) := B.filter (fun x => x∈s ∧ x∈t)
    have sub : B.filter (fun x => dist p x=d) ⊆ (L.biUnion f) ∪ (S.biUnion g) := by
      intro x hx
      obtain ⟨hb,hd⟩ := mem_filter.mp hx
      have ht : x∈t := by simpa [EuclideanGeometry.mem_sphere, t, dist_comm] using hd
      rcases cover x (mem_of_mem_erase hb) with ⟨l,hl,hm⟩ | ⟨s,hs,hm⟩
      · exact mem_union_left _ (mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨hb,hm,ht⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨hb,hm,ht⟩⟩)
    have lf : (L.biUnion f).card ≤ L.card*2 := calc
      _ ≤ ∑ l ∈ L, (f l).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ L, 2 := sum_le_sum fun l hl => line_fibre l (lines l hl) B t
      _ = _ := by simp
    have cf : (S.biUnion g).card ≤ S.card*2 := calc
      _ ≤ ∑ s ∈ S, (g s).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S, 2 := sum_le_sum fun s hs => circle_fibre B s t
        (fun heq => hout (mem_image.mpr ⟨s,hs,heq⟩))
      _ = _ := by simp
    have union := (card_le_card sub).trans (card_union_le _ _)
    omega
  calc A.card-1 = B.card := (card_erase_of_mem hp).symm
       _ = ∑ d ∈ D, (B.filter (fun x => dist p x=d)).card := card_eq_sum_card_image (dist p) B
       _ ≤ ∑ _ ∈ D, 2*(L.card+S.card) := sum_le_sum fun d _ => bound d
       _ = _ := by simp [D,B,Nat.mul_comm]

/-- A finite set of N planar points covered by m lines or circles determines
at least (N−1)/(2m) positive distances. -/
theorem distinct_distances_of_cover (A : Finset Plane) (L : Finset (Set Plane))
    (S : Finset (Sphere Plane)) (lines : ∀ l ∈ L, Collinear ℝ l)
    (cover : ∀ a ∈ A, (∃ l ∈ L, a∈l) ∨ (∃ s ∈ S, a∈s)) :
    A.card-1 ≤ 2*(L.card+S.card)*distinctDistances A := by
  classical
  by_cases few : S.card<A.card
  · obtain ⟨p,hp,h⟩ := pinned_distances A L S lines cover few
    have sub : (A.erase p).image (dist p) ⊆ distanceSet A := by
      intro d hd
      rcases mem_image.mp hd with ⟨q,hq,rfl⟩
      have hq' := mem_erase.mp hq
      exact mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq'.2,hq'.1.symm⟩,rfl⟩
    exact h.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  · by_cases small : A.card≤1
    · omega
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1<A.card)
    have hdist : 0<distinctDistances A := Finset.card_pos.mpr
      ⟨dist a b, mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,hab⟩,rfl⟩⟩
    have hprod := Nat.mul_le_mul_left (2*(L.card+S.card)) hdist
    simp only [Nat.mul_one] at hprod
    omega

end GuthCover
#print axioms GuthCover.distinct_distances_of_cover
