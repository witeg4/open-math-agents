import FermatSeedRanks
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

namespace FermatSeedCompletion
open Finset FermatSeedRanks
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

/-- At every cutoff, the seed's prime factors with multiplicity are bounded
by the core multiplicity and the number of simple Mersenne primes below the cutoff. -/
theorem seed_rank {a c D : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (primes : ∀ p∈S,p.Prime ∧ p≠2) (div : D∣2^a+1)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) (X : ℕ) :
    mass X D ≤ mass X c + (S.filter (fun p => p≤X ∧ ordCompl[2] (1+p)=1)).card := by
  have oddBal := odd_balance_eq ha hc primes bal
  let shift := fun p : ℕ => ordCompl[2] (1+p)
  have pos (p : ℕ) : shift p≠0 := (Nat.ordCompl_pos 2 (by omega : 1+p≠0)).ne'
  have desc (p : ℕ) (hp : p∈S) : shift p≤p := by
    have upper := Nat.ordCompl_le (1+p) 2
    have nd := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+p≠0)
    obtain ⟨k,hk⟩ := (primes p hp).1.odd_of_ne_two (primes p hp).2
    by_contra! too
    change p<ordCompl[2] (1+p) at too
    have eq : ordCompl[2] (1+p)=1+p := by omega
    rw [eq] at nd
    exact nd ⟨k+1,by omega⟩
  have dz : D≠0 := fun e => by simpa [e] using div
  apply cutoff hc.pos.ne' dz (fun p h => (primes p h).1) (fun p _ => pos p) desc
  rw [←oddBal]
  exact mul_dvd_mul (div.trans (dvd_mul_right _ _)) dvd_rfl

#print axioms seed_rank
end FermatSeedCompletion
