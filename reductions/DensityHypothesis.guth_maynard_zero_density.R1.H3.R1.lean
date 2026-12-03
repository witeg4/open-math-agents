import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1
/-! Finite packing for multiplicity-weighted zeros with real heights. -/

namespace BandPack
open Finset

/-- A maximal set of heights at pairwise distance at least one covers the whole
finite set by open intervals of radius one. -/
theorem net (s : Finset ℂ) :
    ∃ a : Finset ℂ, a ⊆ s ∧
      (∀ u ∈ a, ∀ v ∈ a, u ≠ v → 1 ≤ |u.im-v.im|) ∧
      ∀ z ∈ s, ∃ u ∈ a, |z.im-u.im|<1 := by
  classical
  let choices:=s.powerset.filter (fun a => ∀ u ∈ a, ∀ v ∈ a, u≠v → 1≤|u.im-v.im|)
  have empty : (∅ : Finset ℂ) ∈ choices := by simp [choices]
  obtain ⟨a,ha,best⟩:=exists_max_image choices card ⟨_,empty⟩
  obtain ⟨sub,sep⟩:=mem_filter.mp ha
  refine ⟨a,mem_powerset.mp sub,sep,?_⟩
  intro z hz
  by_contra! far
  have nz : z ∉ a := by
    intro own
    have h:=far z own
    have impossible : (1 : ℝ) ≤ 0 := by simpa using h
    linarith
  have larger : insert z a ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz (mem_powerset.mp sub)),?_⟩
    intro u hu v hv uv
    by_cases h₁ : u = z
    · subst u
      have hv' : v ∈ a := (mem_insert.mp hv).resolve_left (Ne.symm uv)
      exact far v hv'
    · have hu' : u ∈ a := (mem_insert.mp hu).resolve_left h₁
      by_cases h₂ : v = z
      · subst v
        rw [abs_sub_comm]
        exact far u hu'
      · exact sep u hu' v ((mem_insert.mp hv).resolve_left h₂) uv
  have h:=best (insert z a) larger
  rw [card_insert_of_notMem nz] at h
  omega

/-- Allowing overlaps gives an upper bound on the complete weighted count. -/
theorem extract (s : Finset ℂ) (w : ℂ → ℕ) :
    ∃ a : Finset ℂ, a ⊆ s ∧ (∀ u ∈ a, ∀ v ∈ a, u ≠ v → 1 ≤ |u.im-v.im|) ∧
      (∑ z ∈ s,w z) ≤ ∑ u ∈ a, ∑ z ∈ s with |z.im-u.im|<1, w z := by
  classical
  obtain ⟨a,sub,sep,cover⟩:=net s
  refine ⟨a,sub,sep,?_⟩
  calc
    (∑ z ∈ s,w z) ≤ ∑ z ∈ s, ∑ u ∈ a, if |z.im-u.im|<1 then w z else 0 := by
      apply sum_le_sum
      intro z hz
      obtain ⟨u,hu,dist⟩:=cover z hz
      have bound:=single_le_sum (f:=fun v : ℂ => if |z.im-v.im|<1 then w z else 0)
        (fun i _ => Nat.zero_le _) hu
      simpa only [if_pos dist] using bound
    _ = _ := by rw [sum_comm]; simp only [sum_filter]

end BandPack


/-! A dyadic zero count is bounded by the number of separated centers times
the largest total multiplicity in a unit neighborhood of a center. -/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1

open DensityHypothesis Finset

/-- Multiplicities in a unit-height neighborhood of a center in the dyadic band. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ σ T : ℝ,
    7 / 10 ≤ σ → σ ≤ 4 / 5 → 2 ≤ T → ∀ c : ℝ, T < c → c ≤ 2 * T →
    ∀ s : Finset ℂ, (∀ z ∈ s, σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧
      z.im ≤ 2 * T ∧ riemannZeta z = 0 ∧ |z.im - c| < 1) →
    ((∑ z ∈ s, analyticOrderNatAt riemannZeta z : ℕ) : ℝ) ≤ A * T ^ η

/-- A bound for distinct zeros with pairwise one-separated imaginary parts. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∀ σ T : ℝ,
    7 / 10 ≤ σ → σ ≤ 4 / 5 → 2 ≤ T → ∀ s : Finset ℂ,
    (∀ z ∈ s, σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧ riemannZeta z = 0) →
    (∀ u ∈ s, ∀ v ∈ s, u ≠ v → 1 ≤ |u.im - v.im|) →
    (s.card : ℝ) ≤ B * T ^ ((30 / 13 : ℝ) * (1 - σ) + η)

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R1.H3 := by
  classical
  intro hlocal hsep ε hε
  obtain ⟨A, hA, hwin⟩ := hlocal (ε / 2) (by positivity)
  obtain ⟨B, hB, hcard⟩ := hsep (ε / 2) (by positivity)
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro σ T hσl hσu hT
  have hTpos : 0 < T := by linarith
  let band := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T}
  let w := analyticOrderNatAt riemannZeta
  have zero_of_support {z : ℂ} (h : z ∈ Function.support w) : riemannZeta z = 0 := by
    by_contra hn
    exact h (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
  have finite : (band ∩ Function.support w).Finite := by
    apply (zetaZeroSet_finite σ (2 * T)).subset
    rintro z ⟨hz, hw⟩
    change σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T at hz
    exact ⟨hz.1, hz.2.1, lt_trans hTpos hz.2.2.1, hz.2.2.2, zero_of_support hw⟩
  let s := finite.toFinset
  have hs {z : ℂ} (hz : z ∈ s) :
      σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧ riemannZeta z = 0 := by
    have hz' := finite.mem_toFinset.mp hz
    exact ⟨hz'.1.1, hz'.1.2.1, hz'.1.2.2.1, hz'.1.2.2.2, zero_of_support hz'.2⟩
  obtain ⟨a, sub, sep, cover⟩ := BandPack.extract s w
  have hb := hcard σ T hσl hσu hT a (fun z hz => hs (sub hz)) sep
  have bound (u : ℂ) (hu : u ∈ a) :
      ((∑ z ∈ s with |z.im - u.im| < 1, w z : ℕ) : ℝ) ≤ A * T ^ (ε / 2) := by
    have h := hs (sub hu)
    apply hwin σ T hσl hσu hT u.im h.2.2.1 h.2.2.2.1
    intro z hz
    obtain ⟨hmem, hdist⟩ := mem_filter.mp hz
    have h := hs hmem
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hdist⟩
  have count_eq : Complex.zeroCountOn riemannZeta band = ∑ z ∈ s, w z := by
    unfold Complex.zeroCountOn
    exact finsum_mem_eq_sum _ finite
  change (Complex.zeroCountOn riemannZeta band : ℝ) ≤ _
  rw [count_eq]
  calc
    _ ≤ ((∑ u ∈ a, ∑ z ∈ s with |z.im - u.im| < 1, w z : ℕ) : ℝ) := by exact_mod_cast cover
    _ = ∑ u ∈ a, ((∑ z ∈ s with |z.im - u.im| < 1, w z : ℕ) : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _u ∈ a, A * T ^ (ε / 2) := sum_le_sum bound
    _ = (a.card : ℝ) * (A * T ^ (ε / 2)) := by simp
    _ ≤ (B * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε / 2)) * (A * T ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = A * B * (T ^ ((30 / 13 : ℝ) * (1 - σ) + ε / 2) * T ^ (ε / 2)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hTpos,
        show (30 / 13 : ℝ) * (1 - σ) + ε / 2 + ε / 2 = (30 / 13 : ℝ) * (1 - σ) + ε by ring]

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1
