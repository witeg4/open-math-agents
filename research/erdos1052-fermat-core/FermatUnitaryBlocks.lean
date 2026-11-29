import FermatBlockRefinement
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1

namespace FermatUnitaryBlocks
open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1

/-- The prime-power product identity of a unitary perfect completion with
binary exponent a, odd core c, and distinct simple odd primes in S. -/
structure Completion (a c : ℕ) (S : Finset ℕ) : Prop where
  odd : Odd c
  simple : ∀ p∈S,p.Prime ∧ p≠2 ∧ ¬p∣c
  balance : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
    (∏ p∈S,(1+p)) = (2*(2^a*c))*(∏ p∈S,p)

theorem power_in_core {a c q k : ℕ} {S : Finset ℕ} (ha : 0<a) (pr : q.Prime)
    (done : Completion a c S) (hit : q^(k+2)∣2^a+1) : q^(k+2)∣c := by
  have primes p (hp : p∈S) := (done.simple p hp).1
  have oddBal := odd_balance_eq ha done.odd (fun p h => ⟨primes p h,(done.simple p h).2.1⟩) done.balance
  have full : q^(k+2)∣c*(∏ p∈S,p) := by
    rw [←oddBal]
    exact (hit.mul_right _).trans (dvd_mul_right _ _)
  have ps := prod_ne_zero_iff.mpr (fun p hp => (primes p hp).ne_zero)
  have hc := done.odd.pos.ne'
  have val := (pr.pow_dvd_iff_le_factorization (mul_ne_zero hc ps)).mp full
  rw [Nat.factorization_mul hc ps,Finsupp.add_apply,factorization_prime_prod primes] at val
  apply (pr.pow_dvd_iff_le_factorization hc).mpr
  by_cases qs : q∈S
  · rw [if_pos qs,Nat.factorization_eq_zero_of_not_dvd (done.simple _ qs).2.2] at val
    omega
  · simpa [qs] using val

/-- Every offset can carry any prescribed number of distinct arbitrarily large
prime powers, all forced into the odd core for every completion along the same progression. -/
theorem core_blocks (offsets : List ℕ) {B D : ℕ} (bp : 0<B) (dp : 0<D) (Y k : ℕ) :
    ∃ C P : ℕ, ∃ qs : List ℕ, 0<P ∧ qs.Nodup ∧
      List.Forall₂ (fun j q => q.Prime ∧ Y<q ∧ ∀ (i c : ℕ) (S : Finset ℕ),
        Completion (B+j+D*(C+P*i)) c S → q^(k+2)∣c) offsets qs := by
  obtain ⟨C,P,qs,pos,uniq,all⟩ := FermatBlockRefinement.block offsets bp dp Y (k+1)
  refine ⟨C,P,qs,pos,uniq,List.Forall₂.imp ?_ all⟩
  rintro j q ⟨pr,lower,hit⟩
  refine ⟨pr,lower,?_⟩
  intro i c S done
  exact power_in_core (by omega) pr done (hit i)

#print axioms core_blocks
end FermatUnitaryBlocks
