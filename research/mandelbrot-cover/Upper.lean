import Strip
import FormalConjectures.Wikipedia.Mandelbrot

namespace HorizontalStrip
open Set Metric

def Covered (s : Set ℂ) (budget : ℝ) : Prop :=
  ∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ),
    (∀ i, 0 ≤ r i) ∧ (s ⊆ ⋃ i, closedBall (z i) (r i)) ∧ (∑ i, (r i)^2) ≤ budget

theorem mono {s t : Set ℂ} {e : ℝ} (h : Covered t e) (incl : s ⊆ t) : Covered s e := by
  obtain ⟨N,z,r,hr,ht,hb⟩ := h
  exact ⟨N,z,r,hr,incl.trans ht,hb⟩

theorem join {s t : Set ℂ} {e f : ℝ} (hs : Covered s e) (ht : Covered t f) :
    Covered (s ∪ t) (e+f) := by
  obtain ⟨M,z,r,hr,hs,hb⟩ := hs
  obtain ⟨N,w,q,hq,ht,hc⟩ := ht
  refine ⟨M+N, Fin.addCases z w, Fin.addCases r q, ?_, ?_, ?_⟩
  · intro i
    exact Fin.addCases (fun j => by simpa using hr j) (fun j => by simpa using hq j) i
  · intro x hx
    rcases hx with hx|hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
      exact mem_iUnion.mpr ⟨Fin.castAdd N i,by simpa using hi⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (ht hx)
      exact mem_iUnion.mpr ⟨Fin.natAdd M j,by simpa using hj⟩
  · simpa [Fin.sum_univ_add] using add_le_add hb hc

theorem boundary_bound {x : ℂ} (hx : x ∈ frontier Mandelbrot.mandelbrotSet) : |x.re| ≤ 2 := by
  have sub : Mandelbrot.mandelbrotSet ⊆ {z : ℂ | ‖z‖ ≤ 2} := by
    intro z hz
    rw [Mandelbrot.mandelbrotSet_eq] at hz
    simpa using hz 1
  have closed : IsClosed {z : ℂ | ‖z‖ ≤ 2} := isClosed_le continuous_norm continuous_const
  exact (Complex.abs_re_le_norm x).trans ((closure_minimal sub closed) (frontier_subset_closure hx))

/-- The area-cover problem on the upper boundary is equivalent to its
restriction to sets at every fixed positive height above the real axis. -/
theorem away_iff :
    (∀ m : ℕ, Covered (frontier Mandelbrot.mandelbrotSet ∩ {z | 0 ≤ z.im}) (1/((m:ℝ)+1))) ↔
    (∀ δ : ℝ, 0 < δ → ∀ m : ℕ,
      Covered (frontier Mandelbrot.mandelbrotSet ∩ {z | δ ≤ z.im}) (1/((m:ℝ)+1))) := by
  constructor
  · intro h δ hδ m
    apply mono (h m)
    exact fun _ hx => ⟨hx.1, hδ.le.trans hx.2⟩
  · intro h m
    let n := 40*(m+1)
    have hn : 0<n := by dsimp [n]; omega
    let δ : ℝ := 1/(n:ℝ)
    have hd : 0 < δ := by dsimp [δ]; positivity
    let low : Set ℂ := {x | |x.re| ≤ 2 ∧ |x.im| ≤ δ}
    have row : Covered low (20/(n:ℝ)) := by
      exact ⟨4*n+1,center n,fun _ => 2/(n:ℝ),fun _ => by positivity,
        fun _ hx => cover hn hx.1 hx.2, cost hn⟩
    have both := join row (h δ hd (2*m+1))
    have total : 20/(n:ℝ) + 1/(((2*m+1:ℕ):ℝ)+1) = 1/((m:ℝ)+1) := by
      dsimp [n]; push_cast; field_simp; ring
    rw [total] at both
    apply mono both
    intro x hx
    by_cases hnear : x.im ≤ δ
    · exact Or.inl ⟨boundary_bound hx.1, by rw [abs_of_nonneg hx.2]; exact hnear⟩
    · exact Or.inr ⟨hx.1,(not_le.mp hnear).le⟩

end HorizontalStrip
#print axioms HorizontalStrip.away_iff
