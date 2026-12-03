import Mathlib

namespace TwinCover

/-- The two neighbors have product (32·3^k)^2 - 1. -/
def both (k : ℕ) : ℕ := (32 * 3^k)^2 - 1

def offsets : ℕ → List ℕ
  | 12 => [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18]
  | 16 => [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 16, 18, 19, 21, 22]
  | 24 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16]
  | 28 => [0, 1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 17, 19, 22, 23, 25]
  | 36 => [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 17, 19, 20, 24]
  | 48 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18]
  | 52 => [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21]
  | _ => []

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
set_option exponentiation.threshold 5000 in
/-- Every sample in the same class needs a distinct covering prime. -/
theorem sixteen : ∀ r ∈ ([12,16,24,28,36,48,52] : List ℕ),
    (offsets r).length = 16 ∧
    ((offsets r).map (fun t => both (r+60*t))).Pairwise Nat.Coprime := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h|h|h|h|h|h|h <;> subst r <;> decide


/-- A factor exceeding one cannot divide two coprime members of the sample. -/
theorem count_factors (xs : List ℕ) (sep : xs.Pairwise Nat.Coprime)
    (s : Finset ℕ) (cover : ∀ i : Fin xs.length, ∃ d ∈ s, 1 < d ∧ d ∣ xs[i.val]) :
    xs.length ≤ s.card := by
  classical
  choose d mem large dvd using cover
  let f (i : Fin xs.length) : s := ⟨d i, mem i⟩
  have inj : Function.Injective f := by
    intro i j heq
    have eq : d i = d j := congrArg Subtype.val heq
    have clash (u v : Fin xs.length) (lt : u < v) (same : d u = d v) : False := by
      have cp := List.pairwise_iff_getElem.mp sep u.val v.val u.isLt v.isLt lt
      have common := Nat.dvd_gcd (dvd u) (same ▸ dvd v : d u ∣ xs[v.val])
      rw [cp.gcd_eq_one] at common
      have one := Nat.eq_one_of_dvd_one common
      have := large u
      omega
    rcases lt_trichotomy i j with lo|eqi|hi
    · exact (clash i j lo eq).elim
    · exact eqi
    · exact (clash j i hi eq.symm).elim
  simpa using Fintype.card_le_of_injective f inj


/-- Any finite factor set covering every exponent in one of the seven other
surviving classes must contain at least sixteen distinct factors. -/
theorem covering_lower_bound (r : ℕ) (hr : r ∈ ([12,16,24,28,36,48,52] : List ℕ))
    (s : Finset ℕ) (cover : ∀ t : ℕ, ∃ d ∈ s, 1 < d ∧ d ∣ both (r+60*t)) :
    16 ≤ s.card := by
  obtain ⟨len,sep⟩ := sixteen r hr
  let xs := (offsets r).map (fun t => both (r+60*t))
  have cov (i : Fin xs.length) : ∃ d ∈ s, 1 < d ∧ d ∣ xs[i.val] := by
    have hi : i.val < (offsets r).length := by simpa [xs] using i.isLt
    simpa [xs, List.getElem_map] using cover ((offsets r)[i.val]'hi)
  simpa [xs,len] using count_factors xs sep s cov

end TwinCover
#print axioms TwinCover.sixteen
#print axioms TwinCover.count_factors
#print axioms TwinCover.covering_lower_bound
