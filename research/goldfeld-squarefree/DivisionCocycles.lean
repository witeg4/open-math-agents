import Mathlib

/-! Division-point cocycles for an additive group with a group action by automorphisms. -/

namespace DivisionCocycles

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- Galois translates of an n-division point of a fixed point differ by n-torsion. -/
theorem torsion_difference (n : ℕ) {x : A} (fixed : ∀ g : G, g • (n • x) = n • x)
    (g : G) : n • (g • x - x) = 0 := by
  let f : A →+ A := ⟨⟨fun y => g • y, smul_zero g⟩, smul_add g⟩
  have move : g • (n • x) = n • (g • x) := f.map_nsmul n x
  rw [nsmul_sub, ← move, fixed, sub_self]

/-- The cocycle law for the translate differences. -/
theorem cocycle (x : A) (g h : G) :
    (g*h) • x - x = (g • x - x) + g • (h • x - x) := by
  rw [mul_smul, smul_sub]
  abel

/-- Two division points give cohomologous cocycles exactly when their multiples
agree modulo the n-multiples of fixed points. This proves the kernel calculation for
the finite Kummer map directly from the defining coboundary relation. -/
theorem coboundary_iff (n : ℕ) (x y : A) :
    (∃ t : A, n • t = 0 ∧ ∀ g : G, (g • x - x) - (g • y - y) = g • t - t) ↔
    (∃ z : A, (∀ g : G, g • z = z) ∧ n • x - n • y = n • z) := by
  constructor
  · rintro ⟨t,ht,eqn⟩
    refine ⟨x-y-t,?_,?_⟩
    · intro g
      simp only [smul_sub]
      calc
        _ = (x-y-t) + (((g • x - x) - (g • y - y)) - (g • t - t)) := by abel
        _ = _ := by rw [eqn]; simp
    · rw [nsmul_sub,nsmul_sub,ht,sub_zero]
  · rintro ⟨z,hz,eqn⟩
    refine ⟨x-y-z,?_,?_⟩
    · rw [nsmul_sub,nsmul_sub,eqn,sub_self]
    · intro g
      simp only [smul_sub,hz]
      abel

end DivisionCocycles
