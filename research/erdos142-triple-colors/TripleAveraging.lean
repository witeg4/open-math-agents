import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A fractional averaging bound for the exceptional-progression problem. -/
namespace TripleAveraging

open Finset

theorem choose {ι : Type*} {S : Finset ι} {b e : ι → ℕ} {k d T K N : ℕ}
    (hk : 0<k) (hd : 0<d) (hS : S.Nonempty)
    (mass : ∑ i∈S,b i=k*d) (cost : ∑ i∈S,e i=T*d)
    (bound : S.card^2*(k+T) ≤ K*N*d^2) :
    ∃ i∈S, 0<b i ∧ k^3*(b i+e i) ≤ K*N*(b i)^3 := by
  have jensen : (k*d)^3 ≤ S.card^2*∑ i∈S,(b i)^3 := by
    rw [←mass]
    exact pow_sum_le_card_mul_sum_pow (fun i (_ : i∈S) => Nat.zero_le (b i)) 2
  have all : (∑ i∈S,k^3*(b i+e i)) ≤ ∑ i∈S,K*N*(b i)^3 := by
    rw [←mul_sum,←mul_sum,sum_add_distrib,mass,cost]
    apply Nat.le_of_mul_le_mul_left (c:=S.card^2) _ (pow_pos (card_pos.mpr hS) 2)
    calc S.card^2*(k^3*(k*d+T*d)) = (k^3*d)*(S.card^2*(k+T)) := by ring
         _ ≤ (k^3*d)*(K*N*d^2) := Nat.mul_le_mul_left _ bound
         _ = K*N*(k*d)^3 := by ring
         _ ≤ K*N*(S.card^2*∑ i∈S,(b i)^3) := Nat.mul_le_mul_left _ jensen
         _ = _ := by ring
  by_contra! fail
  have positive : ∃ i∈S,0<b i := by
    by_contra! bad
    have z := sum_eq_zero (fun i hi => Nat.eq_zero_of_le_zero (bad i hi))
    rw [mass] at z
    exact (Nat.ne_of_gt (Nat.mul_pos hk hd)) z
  obtain ⟨i,hi,bi⟩ := positive
  apply (Nat.not_lt_of_ge all)
  exact sum_lt_sum (fun j hj => by
    by_cases pos : 0 < b j
    · exact (fail j hj pos).le
    · simp [Nat.eq_zero_of_not_pos pos]) ⟨i,hi,fail i hi bi⟩

theorem shift_mass {ι : Type*} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset ι) (D : Finset G) (f : ι → G) :
    ∑ s : G,(A.filter (fun a => s+f a∈D)).card = A.card*D.card := by
  classical
  let r (s : G) (a : ι) := s+f a∈D
  have count (a : ι) : (univ.bipartiteBelow r a).card = D.card := by
    apply card_bij (fun s _ => s+f a)
    · intro s hs
      exact (mem_filter.mp hs).2
    · intro i hi j hj eq
      exact add_right_cancel eq
    · intro y hy
      exact ⟨y-f a,mem_filter.mpr ⟨mem_univ _,by simpa [r] using hy⟩,by simp⟩
  calc _ = ∑ a∈A,(univ.bipartiteBelow r a).card :=
            sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
       _ = _ := by simp [count]

#print axioms choose
#print axioms shift_mass
end TripleAveraging
