import FormalConjectures.ErdosProblems.«1164»
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! Exact finite-time covering formulas for lattice walks. -/

open MeasureTheory Finset Erdos1165 Erdos1164
open scoped ProbabilityTheory

namespace FiniteCover

variable {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ)

theorem last_site (n : ℕ) (ω : Ω) (S : Set (ℤ × ℤ)) :
    Covers X (n+1) ω S ↔ Covers X n ω (S \ {position X (n+1) ω}) := by
  constructor
  · intro h x hx
    obtain ⟨k,hk,eq⟩ := h x hx.1
    have ne : k≠n+1 := by
      rintro rfl
      exact hx.2 (Set.mem_singleton_iff.mpr eq.symm)
    exact ⟨k,by omega,eq⟩
  · intro h x hx
    by_cases he : x=position X (n+1) ω
    · exact ⟨_,le_rfl,he.symm⟩
    · obtain ⟨k,hk,eq⟩ := h x ⟨hx, by simpa using he⟩
      exact ⟨k,by omega,eq⟩

def miss (n : ℕ) (x : ℤ × ℤ) : Set Ω :=
  {ω | ∀ k ≤ n, position X k ω ≠ x}

theorem uncovered (n : ℕ) (S : Finset (ℤ × ℤ)) :
    {ω | Covers X n ω (S : Set (ℤ × ℤ))}=(⋃ x ∈ S, miss X n x)ᶜ := by
  ext ω
  simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_iUnion,exists_prop,miss,Covers,Finset.mem_coe]
  push Not
  rfl

theorem measurable_miss [MeasurableSpace Ω] (h : ∀ k, Measurable (X k)) (n : ℕ) (x : ℤ × ℤ) :
    MeasurableSet (miss X n x) := by
  have eq : miss X n x=⋂ k : Fin (n+1), {ω | position X k ω=x}ᶜ := by
    ext ω
    simp only [miss,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_compl_iff]
    exact ⟨fun a k => a k (by omega),fun a k hk => a ⟨k,by omega⟩⟩
  rw [eq]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.compl
  have hm : Measurable (position X k) := by
    unfold position
    exact Finset.measurable_fun_sum _ (fun i _ => h i)
  exact measurableSet_singleton x |> hm

theorem probability [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (h : ∀ k, Measurable (X k)) (n : ℕ) (S : Finset (ℤ × ℤ)) :
    (ℙ : Measure Ω).real {ω | Covers X n ω (S : Set (ℤ × ℤ))} =
      1-∑ U ∈ S.powerset with U.Nonempty,
            (-1 : ℝ)^(U.card+1)*(ℙ : Measure Ω).real (⋂ x ∈ U, miss X n x) := by
  have hm : MeasurableSet (⋃ x ∈ S, miss X n x) :=
    MeasurableSet.iUnion (fun x => MeasurableSet.iUnion (fun _ => measurable_miss X h n x))
  rw [uncovered,measureReal_compl hm,measureReal_biUnion_eq_sum_powerset (fun x _ => measurable_miss X h n x)]
  simp

/-- Lattice sites of the open disc as a concrete finite set. -/
def discSites (r : ℕ) : Finset (ℤ × ℤ) :=
  (((Finset.Icc (-(r : ℤ)) r).product (Finset.Icc (-(r : ℤ)) r))).filter
    (fun z => z.1^2+z.2^2<(r:ℤ)^2)

theorem discSites_coe (r : ℕ) : (discSites r : Set (ℤ × ℤ))=openDisc r := by
  ext z
  simp only [discSites,Finset.mem_coe,Finset.mem_filter,openDisc,Set.mem_ofPred_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have p : 0≤(r:ℤ) := by positivity
  have bound {a b : ℤ} (u : a^2+b^2<(r:ℤ)^2) : -(r:ℤ)≤a ∧ a≤r := by
    constructor
    · by_contra! lt
      nlinarith [sq_nonneg b,mul_nonneg (show 0≤-a-r by omega) (show 0≤-a+r by omega)]
    · by_contra! lt
      nlinarith [sq_nonneg b,mul_nonneg (show 0≤a-r by omega) (show 0≤a+r by omega)]
  apply Finset.mem_product.mpr
  exact ⟨Finset.mem_Icc.mpr (bound h),Finset.mem_Icc.mpr (bound (a := z.2) (b := z.1) (by simpa only [add_comm] using h))⟩

theorem disc_probability [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (h : IsSimpleRandomWalkSteps X) (n r : ℕ) :
    (ℙ : Measure Ω).real {ω | Covers X n ω (openDisc r)} =
      1-∑ U ∈ (discSites r).powerset with U.Nonempty,
        (-1 : ℝ)^(U.card+1)*(ℙ : Measure Ω).real (⋂ x ∈ U, miss X n x) := by
  simpa only [discSites_coe] using probability X h.measurable n (discSites r)

#print axioms FiniteCover.disc_probability

end FiniteCover
