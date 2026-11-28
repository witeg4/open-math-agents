import Mathlib

namespace ComponentTrap
open Finset

/-- An outside prime dividing a component must be simple. A square in
its shift cannot be supported by a second outside prime. -/
theorem impossible {B U q t : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (ht : t.Prime) (hS : ∀ p∈S,p.Prime)
    (qoff : q.Coprime B) (toff : t.Coprime B) (hit : q∣U) (sq : t^2∣1+q)
    (balance : U*(∏ p∈S,(1+p))=B*(∏ p∈S,p)) : False := by
  have lhs := hit.mul_right (∏ p∈S,(1+p))
  rw [balance] at lhs
  have simple := qoff.dvd_of_dvd_mul_left lhs
  obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp simple
  have inS : q∈S := ((Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp dv).symm ▸ hp
  have twice := (sq.trans (dvd_prod_of_mem (fun p : ℕ => 1+p) inS)).mul_left U
  rw [balance] at twice
  have forbidden := (toff.pow_left 2).dvd_of_dvd_mul_left twice
  have sf : Squarefree (∏ p∈S,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp r hr different
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS r hr)).mpr different)
    · exact fun p hp => (Nat.prime_iff.mp (hS p hp)).squarefree
  exact Nat.squarefree_iff_prime_squarefree.mp sf t ht (by simpa only [pow_two] using forbidden)

/-- A square in the original component already violates the support bound. -/
theorem direct {B U t : ℕ} {S : Finset ℕ} (ht : t.Prime) (hS : ∀ p∈S,p.Prime)
    (toff : t.Coprime B) (sq : t^2∣U)
    (balance : U*(∏ p∈S,(1+p))=B*(∏ p∈S,p)) : False := by
  have twice := sq.mul_right (∏ p∈S,(1+p))
  rw [balance] at twice
  have forbidden := (toff.pow_left 2).dvd_of_dvd_mul_left twice
  have sf : Squarefree (∏ p∈S,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp r hr different
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS r hr)).mpr different)
    · exact fun p hp => (Nat.prime_iff.mp (hS p hp)).squarefree
  exact Nat.squarefree_iff_prime_squarefree.mp sf t ht (by simpa only [pow_two] using forbidden)

/-- Select the exact z-component of the unitary sum. An odd multiple in
its exponent permits use of a single residue test for the entire class. -/
theorem root {n z b k q : ℕ} (hn : n≠0) (hz : z.Prime) (hb : 0<b)
    (exponent : n.factorization z=b*(2*k+1)) (hit : q∣z^b+1) :
    q∣∏ p∈n.primeFactors,(1+p^n.factorization p) := by
  have mem : z∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,
    Nat.dvd_of_factorization_pos (by rw [exponent]; positivity),hn⟩
  have component := dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) mem
  rw [exponent,pow_mul,add_comm 1] at component
  apply dvd_trans hit (dvd_trans _ component)
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  simpa using odd.nat_add_dvd_pow_add_pow (z^b) 1

#print axioms impossible
#print axioms direct
#print axioms root
end ComponentTrap
