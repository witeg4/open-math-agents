import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1
import Mathlib

namespace FermatGraphPacking
open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

def shift (p : ℕ) := ordCompl[2] (1+p)

structure Rules (c D : ℕ) (S : Finset ℕ) : Prop where
  root : ∀ p, p.Prime → ¬p∣c → p∣D → p∈S
  edge : ∀ p∈S, ∀ r, r.Prime → r≠2 → ¬r∣c → r∣1+p → r∈S
  square : ∀ p∈S, ∀ r, r.Prime → r≠2 → r^2∣1+p → r∣c
  clash : ∀ p∈S, ∀ q∈S, p≠q → ∀ r, r.Prime → r≠2 → r∣1+p → r∣1+q → r∣c

theorem rules {c D : ℕ} {S : Finset ℕ} (hc : c≠0) (hd : D≠0)
    (primes : ∀ p∈S,p.Prime) (bal : D*(∏ p∈S,shift p)∣c*(∏ p∈S,p)) :
    Rules c D S := by
  have ps := prod_ne_zero_iff.mpr (fun p hp => (primes p hp).ne_zero)
  have nz (p : ℕ) : shift p≠0 := (Nat.ordCompl_pos 2 (by omega : 1+p≠0)).ne'
  have ds := prod_ne_zero_iff.mpr (fun p (_ : p∈S) => nz p)
  have cap (r : ℕ) (off : ¬r∣c) : D.factorization r + ∑p∈S,(shift p).factorization r ≤
      (if r∈S then 1 else 0) := by
    have key := (Nat.factorization_le_iff_dvd (mul_ne_zero hd ds) (mul_ne_zero hc ps)).mpr bal r
    rwa [Nat.factorization_mul hd ds,Nat.factorization_mul hc ps,Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd off,zero_add,factorization_prime_prod primes,
      Nat.factorization_prod (fun p (_ : p∈S) => nz p),Finsupp.finsetSum_apply] at key
  have sumone (r p : ℕ) (hp : p∈S) : (shift p).factorization r≤∑u∈S,(shift u).factorization r :=
    single_le_sum (f:=fun u => (shift u).factorization r) (fun _ _ => Nat.zero_le _) hp
  have odd (r : ℕ) (pr : r.Prime) (ne : r≠2) : ¬2∣r := by
    obtain ⟨k,h⟩ := pr.odd_of_ne_two ne
    omega
  have unit (r p : ℕ) (pr : r.Prime) (ne : r≠2) (hit : r∣1+p) :
      1≤(shift p).factorization r := (pr.dvd_iff_one_le_factorization (nz p)).mp
    (Nat.dvd_ordCompl_of_dvd_not_dvd hit (odd r pr ne))
  constructor
  · intro r pr off div
    by_contra absent
    have val := cap r off
    simp only [if_neg absent] at val
    have := (pr.dvd_iff_one_le_factorization hd).mp div
    omega
  · intro p hp r pr ne off hit
    by_contra absent
    have val := cap r off
    simp only [if_neg absent] at val
    have := (unit r p pr ne hit).trans (sumone r p hp)
    omega
  · intro p hp r pr ne hit
    by_contra off
    have val := cap r off
    have nd : ¬2∣r^2 := fun h => odd r pr ne (Nat.prime_two.dvd_of_dvd_pow h)
    have square := (pr.pow_dvd_iff_le_factorization (nz p)).mp
      (Nat.dvd_ordCompl_of_dvd_not_dvd hit nd)
    have two := square.trans (sumone r p hp)
    split at val <;> omega
  · intro p hp q hq diff r pr ne left right
    by_contra off
    have val := cap r off
    have small : ({p,q} : Finset ℕ)⊆S := by
      intro u hu
      rcases (show u=p ∨ u=q by simpa using hu) with h|h
      · exact h ▸ hp
      · exact h ▸ hq
    have both := sum_le_sum_of_subset_of_nonneg (f:=fun u => (shift u).factorization r) small
      (fun _ _ _ => Nat.zero_le _)
    simp [diff] at both
    have a := unit r p pr ne left
    have b := unit r q pr ne right
    split at val <;> omega

theorem cut_count {k c : ℕ} (C : Fin k → Finset ℕ)
    (hit : ∀ i, ∃ p∈C i,p∈c.primeFactors)
    (separate : ∀ i j, i≠j → Disjoint (C i) (C j)) : k≤c.primeFactors.card := by
  classical
  choose f inside factor using hit
  let g : Fin k → c.primeFactors := fun i => ⟨f i,factor i⟩
  have inj : Function.Injective g := by
    intro i j same
    by_contra diff
    have e : f i=f j := congrArg Subtype.val same
    exact disjoint_left.mp (separate i j diff) (inside i) (e ▸ inside j)
  simpa using Fintype.card_le_of_injective g inj

theorem fermat_rules {a c t : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (ind : a.factorization 2=t) (primes : ∀ p∈S,p.Prime ∧ p≠2)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) : Rules c (2^(2^t)+1) S := by
  have f := fermat_dvd_seed ha
  rw [ind] at f
  apply rules hc.pos.ne' (by positivity) (fun p h => (primes p h).1)
  rw [←odd_balance_eq ha hc primes bal]
  exact mul_dvd_mul (f.trans (dvd_mul_right _ _)) dvd_rfl

#print axioms rules
#print axioms cut_count
#print axioms fermat_rules
end FermatGraphPacking
