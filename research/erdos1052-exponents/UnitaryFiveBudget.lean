import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-! Prime factors of the dyadic exponent counted with multiplicity in the 3⁵ branch.
The extraction lemma is from the merged exponent-eleven reduction, PR #35627. -/
namespace UnitaryFiveBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main

def cost (m : ℕ) :=
  (m.primeFactorsList.filter (fun p => p%3=0)).length +
  (m.primeFactorsList.filter (fun p => p%3=2)).length

def simple (n : ℕ) := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))

theorem reserved {n j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (odd : padicValNat 2 n % 2=1) (X : Finset ℕ) (sub : X⊆simple n)
    (off : ∀ q∈X, ¬q∣2^padicValNat 2 n+1)
    (div : 3^j∣∏ q∈X,(q+1)) : 1+cost (padicValNat 2 n)+j ≤ n.factorization 3 := by
  have hn := h.2.ne'
  have hs : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    by_contra ne
    exact r3 ((only r).mp ⟨pr,r2,(pr.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
  have three : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (show 3∣3^2 by decide).trans ((only 3).mpr rfl).2.2, hn⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h three (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ q:ℕ, q.Prime → q∣3^(n.factorization 3) → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨_,seed,_,_,square,_,_,_⟩ := facts hP hK E
  have not2 : ¬2∣2^(padicValNat 2 n)+1 := by
    have d := dvd_pow_self 2 (by omega : padicValNat 2 n≠0)
    omega
  have lim := E1052Multiplicity.count_from_sources _ _ j (simple n) X odd
    (fun q pr res hit => square q pr (by rintro rfl; exact not2 ((dvd_mul_right 2 2).trans hit))
      (by simp only [Finset.mem_singleton]; omega) hit)
    (fun q pr hit res => seed q pr (by rintro rfl; exact not2 hit)
      (by simp only [Finset.mem_singleton]; omega) hit)
    sub off div (fun _ hS hit => budget_kernel3 hP (by simp) E hS hit)
  simpa only [cost,Nat.add_assoc] using lim

theorem exponent_five {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (e : n.factorization 3=5)
    (odd : padicValNat 2 n % 2=1) : cost (padicValNat 2 n)≤4 := by
  have lim := reserved (j:=0) h only odd ∅ (by simp) (by simp) (by simp)
  omega

/-- In the prime-power family, primes 2 modulo 3 have exponent at most four. -/
theorem prime_power {n d k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (e : n.factorization 3=5)
    (odd : padicValNat 2 n % 2=1) (pr : d.Prime) (res : d%3=2)
    (eq : padicValNat 2 n=d^k) : k≤4 := by
  have lim := exponent_five h only e odd
  rw [eq] at lim
  simpa [cost,pr.primeFactorsList_pow,res] using lim

#print axioms prime_power
#print axioms reserved
#print axioms exponent_five

private theorem not_five {m : ℕ} (odd : m%2=1) : ¬5∣2^m+1 := by
  have pow4 (k : ℕ) : 2^(4*k)%5=1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.mul_succ,pow_add,Nat.mul_mod,ih]
      decide
  obtain eq|eq : m=4*(m/4)+1 ∨ m=4*(m/4)+3 := by omega
  all_goals
    intro h
    rw [Nat.dvd_iff_mod_eq_zero,eq,pow_add,Nat.add_mod,Nat.mul_mod,pow4] at h
    norm_num at h

private theorem eleven_requires_five {m : ℕ} (odd : Odd m) (hit : 11∣2^m+1) : 5∣m := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at z
  have root : (-2:ZMod 11)^m=1 := by
    rw [odd.neg_pow]
    linear_combination -z
  have ord : orderOf (-2:ZMod 11)=5 := by
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact orderOf_eq_prime (by decide) (by decide)
  rw [← ord]
  exact orderOf_dvd_of_pow_eq_one root

/-- With the two nonroot primes present, at most two counted factors remain. -/
theorem two_reserved {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (e : n.factorization 3=5)
    (odd : padicValNat 2 n % 2=1) (five : 5∣n) (eleven : 11∣n)
    (off_five : ¬5∣padicValNat 2 n) : cost (padicValNat 2 n)≤2 := by
  have inS {q:ℕ} (pr : q.Prime) (q2 : q≠2) (q3 : q≠3) (dv : q∣n) : q∈simple n := by
    simp only [simple,mem_filter,mem_erase,mem_singleton]
    exact ⟨⟨q2,Nat.mem_primeFactors.mpr ⟨pr,dv,h.2.ne'⟩⟩,q3⟩
  have both : ({5,11}:Finset ℕ)⊆simple n := by
    simpa only [insert_subset_iff,singleton_subset_iff] using
      And.intro (inS (by decide) (by decide) (by decide) five)
        (inS (by decide) (by decide) (by decide) eleven)
  have off : ∀ q∈({5,11}:Finset ℕ), ¬q∣2^padicValNat 2 n+1 := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact not_five odd
    · exact fun hit => off_five (eleven_requires_five (Nat.odd_iff.mpr odd) hit)
  have lim := reserved (j:=2) h only odd {5,11} both off (by decide)
  omega

#print axioms two_reserved

end UnitaryFiveBudget
