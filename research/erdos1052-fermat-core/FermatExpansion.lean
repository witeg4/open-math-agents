import FermatSeedRanks
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace FermatExpansion
open Finset ArithmeticFunction

/-- Expanding a simple prime into its complete shifted odd part preserves the
remaining divisibility balance and charges every child multiplicity. -/
theorem expand {c p v : ℕ} {S : Finset ℕ} {d : ℕ → ℕ}
    (member : p∈S) (prime : p.Prime) (hv : v≠0) (hd : d p≠0) (small : d p≤p)
    (bal : (p*v)*(∏ q∈S,d q) ∣ c*(∏ q∈S,q)) :
    (v*d p)*(∏ q∈S.erase p,d q) ∣ c*(∏ q∈S.erase p,q) ∧
    v*d p≤p*v ∧
    cardFactors (v*d p)+1=cardFactors (p*v)+cardFactors (d p) := by
  classical
  constructor
  · rw [← mul_prod_erase S d member,← mul_prod_erase S (fun q : ℕ => q) member] at bal
    apply (Nat.mul_dvd_mul_iff_left prime.pos).mp
    convert bal using 1 <;> ring
  · constructor
    · simpa [mul_comm] using Nat.mul_le_mul_left v small
    · rw [cardFactors_mul hv hd,cardFactors_mul prime.ne_zero hv,cardFactors_apply_prime prime]
      omega

/-- The cutoff theorem applies again after the expansion, with the same core. -/
theorem expanded_rank {c p v : ℕ} {S : Finset ℕ} {d : ℕ → ℕ}
    (hc : c≠0) (hv : v≠0) (member : p∈S)
    (primes : ∀ r∈S,r.Prime) (pos : ∀ r∈S,d r≠0) (desc : ∀ r∈S,d r≤r)
    (bal : (p*v)*(∏ q∈S,d q) ∣ c*(∏ q∈S,q)) (X : ℕ) :
    FermatSeedRanks.mass X (v*d p) ≤ FermatSeedRanks.mass X c +
      ((S.erase p).filter (fun r => r≤X ∧ d r=1)).card :=
  FermatSeedRanks.cutoff hc (mul_ne_zero hv (pos _ member))
    (fun r h => primes r (mem_of_mem_erase h))
    (fun r h => pos r (mem_of_mem_erase h))
    (fun r h => desc r (mem_of_mem_erase h))
    (expand member (primes _ member) hv (pos _ member) (desc _ member) bal).1 X

#print axioms expand
#print axioms expanded_rank
end FermatExpansion
