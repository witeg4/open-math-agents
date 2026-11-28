import Mathlib
namespace GuthMotion
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Coordinates at height z on the Elekes–Sharir line indexed by the
ordered pair (p,q). Both horizontal coordinates are doubled. -/
def lineAt (p q : Plane) (z : ℝ) : ℝ × ℝ :=
  (p 0+q 0+z*(p 1-q 1), p 1+q 1+z*(q 0-p 0))

private lemma scalar {a b c d : ℝ} (h : a*c+b*d=0) (hn : c ≠ 0 ∨ d ≠ 0) :
    ∃! z : ℝ, a+z*d=0 ∧ b-z*c=0 := by
  by_cases hd : d=0
  · have hc := hn.resolve_right (not_not_intro hd)
    subst d
    have ha : a=0 := (mul_eq_zero.mp (by simpa using h)).resolve_right hc
    refine ⟨b/c, ⟨by simp [ha], by field_simp <;> ring⟩, ?_⟩
    rintro y ⟨_,hy⟩
    apply (eq_div_iff hc).2
    linarith
  · refine ⟨-a/d, ⟨by field_simp; ring, ?_⟩, ?_⟩
    · field_simp
      linarith
    · rintro y ⟨hy,_⟩
      apply (eq_div_iff hd).2
      linarith

private lemma distance_sq (p q : Plane) :
    dist p q ^ 2 = (q 0-p 0)^2+(q 1-p 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  ring

/-- Distinct displacements of equal length determine exactly one height at
which the two motion lines intersect. -/
theorem intersection {a b c d : Plane} (hd : dist a b = dist c d)
    (hne : b-a ≠ d-c) : ∃! z : ℝ, lineAt a c z = lineAt b d z := by
  have hsq := congrArg (fun x : ℝ => x^2) hd
  change dist a b^2 = dist c d^2 at hsq
  rw [distance_sq, distance_sq] at hsq
  let u := b 0-a 0
  let v := b 1-a 1
  let s := d 0-c 0
  let t := d 1-c 1
  have nd : u-s ≠ 0 ∨ v-t ≠ 0 := by
    by_contra! H
    apply hne
    ext i
    fin_cases i
    · exact sub_eq_zero.mp H.1
    · exact sub_eq_zero.mp H.2
  have orth : (u+s)*(u-s)+(v+t)*(v-t)=0 := by
    change u^2+v^2 = s^2+t^2 at hsq
    nlinarith
  have eqv (z : ℝ) : lineAt a c z = lineAt b d z ↔
      (u+s)+z*(v-t)=0 ∧ (v+t)-z*(u-s)=0 := by
    simp only [lineAt, Prod.mk.injEq, u,v,s,t]
    constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith
  obtain ⟨z,hz,uniq⟩ := scalar orth nd
  exact ⟨z,(eqv z).mpr hz,fun y hy => uniq y ((eqv y).mp hy)⟩

/-- At a specified motion point, a given starting point has at most one image. -/
theorem fixed_source {p q r : Plane} {z : ℝ} (h : lineAt p q z=lineAt p r z) : q=r := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  dsimp [lineAt] at hx hy
  have h₁ : q 0-r 0 = z*(q 1-r 1) := by linarith
  have h₂ : q 1-r 1 = -z*(q 0-r 0) := by linarith
  have hz : 0<1+z^2 := by positivity
  have hh : (1+z^2)*(q 0-r 0)=0 := by
    calc _ = (q 0-r 0)+z*(z*(q 0-r 0)) := by ring
         _ = (q 0-r 0)-z*(q 1-r 1) := by rw [h₂]; ring
         _ = 0 := by linarith
  have he := (mul_eq_zero.mp hh).resolve_left hz.ne'
  ext i
  fin_cases i
  · exact sub_eq_zero.mp he
  · exact sub_eq_zero.mp (by simpa [he] using h₂)

open Finset
open scoped Classical
/-- No affine plane contains more than N motion lines from an N-point set.
The two coefficients at heights zero and one determine the second endpoint
once the first is fixed. -/
theorem coplanar_le (A : Finset Plane) (α β γ δ : ℝ) (hn : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) :
    ((A ×ˢ A).filter (fun e => ∀ z : ℝ,
      α*(lineAt e.1 e.2 z).1 + β*(lineAt e.1 e.2 z).2 + γ*z=δ)).card ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    exact (mem_product.mp (mem_filter.mp he).1).1
  · rintro ⟨p,q⟩ hp ⟨s,r⟩ hr he
    change p=s at he
    subst s
    have q₀ := (mem_filter.mp hp).2 0
    have q₁ := (mem_filter.mp hp).2 1
    have r₀ := (mem_filter.mp hr).2 0
    have r₁ := (mem_filter.mp hr).2 1
    simp only [lineAt,zero_mul,one_mul,add_zero,mul_zero,mul_one] at q₀ q₁ r₀ r₁
    have h : 0 < α^2+β^2 := by
      by_contra! h
      have ha : α=0 := by by_contra hnα; nlinarith [sq_pos_of_ne_zero hnα, sq_nonneg β]
      have hb : β=0 := by by_contra hnβ; nlinarith [sq_pos_of_ne_zero hnβ, sq_nonneg α]
      simp [ha,hb] at q₀ q₁ hn
      exact hn (by linarith)
    let x := q 0-r 0
    let y := q 1-r 1
    have h₀ : α*x+β*y=0 := by dsimp [x,y]; linarith
    have h₁ : -α*y+β*x=0 := by dsimp [x,y]; linarith
    have hx : x=0 := (mul_eq_zero.mp (show (α^2+β^2)*x=0 by
      linear_combination α*h₀ + β*h₁)).resolve_left h.ne'
    have hy : y=0 := (mul_eq_zero.mp (show (α^2+β^2)*y=0 by
      linear_combination β*h₀ - α*h₁)).resolve_left h.ne'
    have hqr : q = r := by
      ext i
      fin_cases i
      · exact sub_eq_zero.mp hx
      · exact sub_eq_zero.mp hy
    exact congrArg (fun v : Plane => (p,v)) hqr

/-- The endpoint labels of a motion line are recovered from two heights. -/
theorem labels_unique {a b c d : Plane}
    (h₀ : lineAt a b 0=lineAt c d 0) (h₁ : lineAt a b 1=lineAt c d 1) : a=c ∧ b=d := by
  obtain ⟨h₀x,h₀y⟩ := Prod.mk.inj h₀
  obtain ⟨h₁x,h₁y⟩ := Prod.mk.inj h₁
  simp only [lineAt,zero_mul,one_mul,add_zero] at h₀x h₀y h₁x h₁y
  have ha₀ : a 0 = c 0 := by linarith
  have ha₁ : a 1 = c 1 := by linarith
  have hb₀ : b 0 = d 0 := by linarith
  have hb₁ : b 1 = d 1 := by linarith
  constructor
  · ext i
    fin_cases i
    · exact ha₀
    · exact ha₁
  · ext i
    fin_cases i
    · exact hb₀
    · exact hb₁

open Finset
open scoped Classical
abbrev Motion := ℝ × (ℝ × ℝ)

private noncomputable def linesThrough (A : Finset Plane) (x : Motion) : Finset (Plane × Plane) :=
  (A ×ˢ A).filter (fun e => lineAt e.1 e.2 x.1 = x.2)

theorem multiplicity_le (A : Finset Plane) (x : Motion) : (linesThrough A x).card ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    exact (mem_product.mp (mem_filter.mp he).1).1
  · rintro ⟨p,q⟩ hp ⟨s,t⟩ ht he
    change p=s at he
    subst s
    exact Prod.ext rfl (fixed_source ((mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm))

/-- A finite set of motion points carrying all the nontranslation configurations,
with at most r(r−1) ordered configurations charged to a point of multiplicity r. -/
theorem charge (A : Finset Plane) :
    let P := A.offDiag
    let E := (P ×ˢ P).filter (fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2 ∧
      q.1.2-q.1.1 ≠ q.2.2-q.2.1 ∧ q.1.2-q.1.1 ≠ -(q.2.2-q.2.1))
    ∃ X : Finset Motion, E.card ≤ ∑ x ∈ X, (linesThrough A x).card*((linesThrough A x).card-1) := by
  classical
  intro P E
  let height (q : (Plane×Plane)×(Plane×Plane)) := Classical.epsilon
    (fun z : ℝ => lineAt q.1.1 q.2.1 z = lineAt q.1.2 q.2.2 z)
  let center (q : (Plane×Plane)×(Plane×Plane)) : Motion :=
    (height q, lineAt q.1.1 q.2.1 (height q))
  let X := E.image center
  refine ⟨X, ?_⟩
  have fibre (x : Motion) : (E.filter (fun q => center q=x)).card ≤
      (linesThrough A x).offDiag.card := by
    apply card_le_card_of_injOn (fun q => ((q.1.1,q.2.1),(q.1.2,q.2.2)))
    · intro q hq
      obtain ⟨hq,hx⟩ := mem_filter.mp hq
      obtain ⟨hp,h⟩ := mem_filter.mp hq
      obtain ⟨h₁,h₂⟩ := mem_product.mp hp
      obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp h₁
      obtain ⟨hc,hd,_⟩ := mem_offDiag.mp h₂
      have inter : lineAt q.1.1 q.2.1 (height q) = lineAt q.1.2 q.2.2 (height q) :=
        Classical.epsilon_spec (intersection h.1 h.2.1).exists
      subst x
      apply mem_offDiag.mpr
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,rfl⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨hb,hd⟩,inter.symm⟩,
        fun heq => hab (congrArg Prod.fst heq)⟩
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ _ ⟨⟨e,f⟩,⟨g,h⟩⟩ _ eq
      simpa only [Prod.mk.injEq, and_assoc, and_left_comm, and_comm] using eq
  calc E.card = ∑ x ∈ X, (E.filter (fun q => center q=x)).card :=
        card_eq_sum_card_fiberwise fun q hq => mem_image_of_mem center hq
       _ ≤ ∑ x ∈ X, (linesThrough A x).offDiag.card := sum_le_sum fun x _ => fibre x
       _ = _ := by simp only [offDiag_card,Nat.mul_sub,Nat.mul_one]


/-- Counting ordered pairs by how many objects pass through each point. -/
lemma layer_count {α : Type*} (X : Finset α) (r : α → ℕ) (N : ℕ)
    (hr : ∀ x ∈ X, r x ≤ N) :
    ∑ x ∈ X, r x*(r x-1) =
      ∑ k ∈ range (N+1), ((X.filter (fun x => k < r x)).card)*(k*2) := by
  classical
  have row (x) (hx : x ∈ X) :
      r x*(r x-1) = ∑ k ∈ range (N+1), (if k < r x then k*2 else 0) := by
    rw [← Finset.sum_range_id_mul_two, Finset.sum_mul, ← Finset.sum_filter]
    congr 1
    ext k
    simp only [mem_filter,mem_range]
    constructor
    · intro hk
      exact ⟨by have := hr x hx; omega, hk⟩
    · exact And.right
  calc _ = ∑ x ∈ X, ∑ k ∈ range (N+1), (if k < r x then k*2 else 0) := sum_congr rfl row
       _ = ∑ k ∈ range (N+1), ∑ x ∈ X, (if k < r x then k*2 else 0) := sum_comm
       _ = _ := by
         apply sum_congr rfl
         intro k _
         rw [← Finset.sum_filter]
         simp

/-- The harmonic loss in the Guth–Katz argument from a uniform rich-point
bound. The estimate concerns an arbitrary finite family of multiplicities. -/
theorem rich_energy {α : Type*} (X : Finset α) (r : α → ℕ) (N : ℕ) (K : ℝ)
    (hr : ∀ x ∈ X, r x ≤ N) (hK : 0 ≤ K)
    (rich : ∀ k, 0 < k → (((X.filter (fun x => k < r x)).card : ℝ) * (k:ℝ)^2) ≤ K) :
    (∑ x ∈ X, r x*(r x-1) : ℕ) ≤ (2*K)*(1+Real.log N) := by
  classical
  rw [layer_count X r N hr, Nat.cast_sum]
  have term (k : ℕ) : ((((X.filter (fun x => k < r x)).card)*(k*2) : ℕ) : ℝ) ≤
      (2*K)*(k:ℝ)⁻¹ := by
    by_cases hz : k=0
    · simp [hz]
    have hk : 0<(k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hk).mpr
    push_cast
    nlinarith only [rich k (Nat.pos_of_ne_zero hz)]
  have hsum : ∑ k ∈ range (N+1), (k:ℝ)⁻¹ = harmonic N := by
    rw [sum_range_succ',harmonic]
    simp
  calc _ ≤ ∑ k ∈ range (N+1), (2*K)*(k:ℝ)⁻¹ := sum_le_sum fun k _ => term k
       _ = (2*K)*(harmonic N : ℝ) := by rw [← Finset.mul_sum,hsum]
       _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
end GuthMotion
#print axioms GuthMotion.intersection
#print axioms GuthMotion.labels_unique
#print axioms GuthMotion.coplanar_le
#print axioms GuthMotion.charge
#print axioms GuthMotion.rich_energy
