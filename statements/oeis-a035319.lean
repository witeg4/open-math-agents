import Mathlib

/-!
# A035319. Rooted orientable maps with one vertex and one face

Source: https://oeis.org/A035319
Credit: @witeg4

In positive genus n, the 2n edges have 4n darts. Label the root dart 0 and
follow the oriented cyclic order at the unique vertex to label all remaining
darts. This fixes every label, so no quotient by relabelings is needed.
An edge pairs two darts. Traversing an edge and taking the next dart at its
endpoint gives the face permutation. One orbit means that there is one face.
The Euler characteristic is then 1 - 2n + 1, giving genus n.
-/

namespace OMA.S_oeis_a035319

/-- Edge pairings of canonically rooted darts with exactly one face. -/
def OneFacePairing (n : ℕ) (pair : Equiv.Perm (Fin (4 * n))) : Prop :=
  (∀ d, pair (pair d) = d) ∧ (∀ d, pair d ≠ d) ∧
    ∀ u v : Fin (4 * n), ∃ k : ℕ, ((finRotate (4 * n) * pair) ^ k) u = v

/-- The sequence counts the empty genus-zero map once. -/
noncomputable def rootedMapCount (n : ℕ) : ℕ :=
  if n = 0 then 1 else Nat.card {pair : Equiv.Perm (Fin (4 * n)) // OneFacePairing n pair}

/-- The factorial and odd double-factorial formulas with denominators cleared. -/
theorem main : ∀ n : ℕ,
    rootedMapCount n * (2 ^ (2 * n) * (2 * n + 1).factorial) = (4 * n).factorial ∧
    rootedMapCount n * (2 * n + 1) = ∏ j ∈ Finset.range (2 * n), (2 * j + 1) := by
  sorry

end OMA.S_oeis_a035319
