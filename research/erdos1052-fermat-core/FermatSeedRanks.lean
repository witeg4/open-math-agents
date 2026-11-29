import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace FermatSeedRanks
open Finset

/-- The number of prime factors at most X, counted with multiplicity. -/
def mass (X n : ℕ) := ∑ r∈range (X+1), n.factorization r

theorem mass_mul {x y : ℕ} (hx : x≠0) (hy : y≠0) (X : ℕ) :
    mass X (x*y)=mass X x+mass X y := by
  simp only [mass,Nat.factorization_mul hx hy,Finsupp.add_apply,sum_add_distrib]

theorem mass_prod {S : Finset ℕ} {d : ℕ → ℕ} (pos : ∀ p∈S,d p≠0) (X : ℕ) :
    mass X (∏ p∈S,d p)=∑ p∈S,mass X (d p) := by
  unfold mass
  simp only [Nat.factorization_prod pos,Finsupp.finsetSum_apply]
  exact sum_comm

theorem mass_prime {p : ℕ} (pp : p.Prime) (X : ℕ) :
    mass X p=if p≤X then 1 else 0 := by
  unfold mass
  simp only [pp.factorization,Finsupp.single_apply]
  rw [sum_ite_eq]
  simp [Nat.lt_succ_iff]

theorem mass_positive {x X : ℕ} (hx : 1<x) (small : x≤X) : 1≤mass X x := by
  let r:=x.minFac
  have pr : r.Prime := Nat.minFac_prime (by omega)
  have dv : r∣x := Nat.minFac_dvd _
  have vr := (pr.dvd_iff_one_le_factorization (by omega : x≠0)).mp dv
  have bound := (Nat.le_of_dvd (by omega : 0<x) dv).trans small
  exact vr.trans (single_le_sum (f:=fun j => x.factorization j) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega : r<X+1)))

/-- The cumulative seed factor count is dominated at every size by the core
and one unit for each terminal simple prime. Only a divisor of the seed balance is needed. -/
theorem cutoff {c U : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c≠0) (hU : U≠0)
    (primes : ∀ p∈S,p.Prime) (pos : ∀ p∈S,d p≠0) (descent : ∀ p∈S,d p≤p)
    (balance : U*(∏ p∈S,d p)∣c*(∏ p∈S,p)) (X : ℕ) :
    mass X U ≤ mass X c + (S.filter (fun p => p≤X ∧ d p=1)).card := by
  classical
  have ps := prod_ne_zero_iff.mpr (fun p hp => (primes p hp).ne_zero)
  have ds := prod_ne_zero_iff.mpr pos
  obtain ⟨k,eq⟩ := balance
  have hk : k≠0 := fun h => (mul_ne_zero hc ps) (by simpa [h] using eq)
  have val := congrArg (mass X) eq
  rw [mass_mul hc ps, mass_mul (mul_ne_zero hU ds) hk, mass_mul hU ds,
    mass_prod (fun p hp => (primes p hp).ne_zero),mass_prod pos] at val
  have lower (p : ℕ) (hp : p∈S) :
      mass X p ≤ mass X (d p) + (if p≤X ∧ d p=1 then 1 else 0) := by
    rw [mass_prime (primes _ hp)]
    by_cases little : p≤X
    · by_cases endpt : d p=1
      · simp [little,endpt]
      · have positive := pos _ hp
        simpa [little,endpt] using mass_positive (by omega : 1<d p) ((descent _ hp).trans little)
    · simp [little]
  have budget := sum_le_sum lower
  rw [sum_add_distrib,←card_filter] at budget
  omega

#print axioms cutoff
end FermatSeedRanks
