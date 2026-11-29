import FermatBasin
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

/-! A uniform sieve for Fermat or seed factors reaching a finite target at any depth. -/
namespace FermatBasinCompletion
open Finset FermatBasin ArithmeticFunction
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

theorem weight_le (B : Finset ℕ) (n : ℕ) : weight B n ≤ cardFactors n := by
  classical
  rw [cardFactors_eq_sum_factorization]
  change (∑ p∈B,n.factorization p) ≤ ∑ p∈n.factorization.support,n.factorization p
  calc
    _ = ∑ p∈(B ∩ n.factorization.support),n.factorization p := by
      symm
      apply sum_subset inter_subset_left
      intro p pb pm
      by_contra! nz
      exact pm (mem_inter.mpr ⟨pb,Finsupp.mem_support_iff.mpr (by omega)⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; omega)

theorem seed_basin {a c D : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (primes : ∀ p∈S,p.Prime ∧ p≠2) (div : D∣2^a+1)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) (T : Finset ℕ) :
    (D.primeFactors.filter (reaches (fun p => ordCompl[2] (1+p)) T)).card ≤
      cardFactors c + (S ∩ T).card := by
  classical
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

  let B := basin shift T D
  let R := D.primeFactors.filter (reaches shift T)
  have sub : R⊆B := by
    intro p hp
    obtain ⟨pf,reach⟩ := mem_filter.mp hp
    have little := Nat.le_of_dvd (Nat.pos_of_ne_zero dz) (Nat.dvd_of_mem_primeFactors pf)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),reach⟩
  have count : R.card ≤ weight B D := calc
    R.card = ∑ _p∈R,1 := by simp
    _ ≤ ∑ p∈R,D.factorization p := by
      apply sum_le_sum
      intro p h
      have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
      exact (pr.dvd_iff_one_le_factorization dz).mp (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have residual : D*(∏ p∈S,shift p) ∣ c*(∏ p∈S,p) := by
    rw [←oddBal]
    exact mul_dvd_mul (div.trans (dvd_mul_right _ _)) dvd_rfl
  exact count.trans ((FermatBasin.bound hc.pos.ne' dz (fun p h => (primes p h).1)
    (fun p _ => pos p) desc residual T D).trans (Nat.add_le_add_right (weight_le B c) _))

#print axioms seed_basin
end FermatBasinCompletion
