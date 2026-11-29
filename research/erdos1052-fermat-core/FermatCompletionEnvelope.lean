import FermatRootEnvelope
import FermatSeedCompletion
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1

namespace FermatCompletionEnvelope
open Finset FermatSeedRanks FermatRootEnvelope FermatSeedCompletion
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1

/-- An adjustable, explicit square-root-scale bound on the number of distinct
Fermat factors in any completion. The cutoff H may be chosen after t is known. -/
theorem index_bound {a c t H : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (ht : a.factorization 2=t) (hH : 0<H) (primes : ∀ p∈S,p.Prime ∧ p≠2)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) :
    (2^(2^t)+1 : ℕ).primeFactors.card ≤ mass (2^H) c + H + 2^t/H := by
  have f := fermat_dvd_seed ha
  rw [ht] at f
  apply envelope (S:=S) (by positivity) hH _ (fun p h => (primes p h).1)
    (seed_rank ha hc primes f bal (2^H))
  rw [pow_succ]
  have high : 1 < (2:ℕ)^(2^t) := one_lt_pow₀ (by decide) (by positivity)
  omega

#print axioms index_bound
end FermatCompletionEnvelope
