import UnitaryFiveBudget

/-! Extra nonroot sources for the unique repeated odd prime 3 of exponent seven. -/
set_option maxRecDepth 8000
namespace UnitarySevenBudget
open Finset UnitaryFiveBudget
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem bounds {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (e : n.factorization 3=7)
    (odd : padicValNat 2 n%2=1) :
    cost (padicValNat 2 n)≤4 ∧ (7∣padicValNat 2 n → cost (padicValNat 2 n)≤3) ∧
      (13∣padicValNat 2 n → cost (padicValNat 2 n)≤1) := by
  let m := padicValNat 2 n
  have hs : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra ne
    exact r3 ((only r).mp ⟨pr,r2,(pr.pow_dvd_iff_le_factorization perfect.2.ne').mpr (by omega)⟩)
  have three : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (show 3∣3^2 by decide).trans ((only 3).mpr rfl).2.2, perfect.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one perfect three (by decide) hs
  rw [e,Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ q:ℕ, q.Prime → q∣3^7 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨nextPrime,root,_,apart,_,_,fixed,_⟩ := facts hP hK E
  let good := fun q : ℕ => q∈simple n ∧ ¬q∣2^m+1
  have child {p q : ℕ} (pr : q.Prime) (q2 : q≠2) (q3 : q∉({3}:Finset ℕ))
      (pm : p∈simple n) (edge : q∣p+1) : good q :=
    ⟨nextPrime q pr q2 q3 p pm edge,fun seed => apart q pr q2 q3 seed p pm edge⟩
  have seed_mem {p d : ℕ} (pr : p.Prime) (p2 : p≠2) (p3 : p∉({3}:Finset ℕ))
      (seed : p∣2^d+1) (dm : d∣m) : p∈simple n := by
    apply root p pr p2 p3
    obtain ⟨k,eq⟩ := dm
    have ko := (Nat.odd_mul.mp (eq ▸ (Nat.odd_iff.mpr odd) : Odd (d*k))).2
    change p∣2^m+1
    rw [eq,pow_mul]
    exact seed.trans (by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^d) 1)
  have limit (S : Finset ℕ) (j : ℕ) (all : ∀ q∈S, good q) (res : 3^j∣∏ q∈S,(q+1)) :
      1+cost m+j≤7 := by
    have lim := reserved perfect only odd S (fun q hq => (all q hq).1)
      (fun q hq => (all q hq).2) res
    rwa [e] at lim
  have g547 : 547∈simple n := fixed 547 (by norm_num) (by decide) (by decide) (by decide)
  have g137 : good 137 := child (by decide) (by decide) (by decide) g547 (by decide)
  have g23 : good 23 := child (by decide) (by decide) (by decide) g137.1 (by decide)
  change cost m≤4 ∧ (7∣m → cost m≤3) ∧ (13∣m → cost m≤1)
  refine ⟨?_,?_,?_⟩
  · have h := limit {137,23} 2 (by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl <;> assumption) (by decide)
    omega
  · intro div
    have g43 : 43∈simple n := seed_mem (by decide) (by decide) (by decide) (by decide) div
    have g11 : good 11 := child (by decide) (by decide) (by decide) g43 (by decide)
    have h := limit {137,23,11} 3 (by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl <;> assumption) (by decide)
    omega
  · intro div
    have g2731 : 2731∈simple n := seed_mem (by norm_num) (by decide) (by decide) (by decide) div
    have g683 : good 683 := child (by norm_num) (by decide) (by decide) g2731 (by decide)
    have g19 : good 19 := child (by decide) (by decide) (by decide) g683.1 (by decide)
    have g5 : good 5 := child (by decide) (by decide) (by decide) g19.1 (by decide)
    have h := limit {137,23,683,5} 5 (by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl <;> assumption) (by decide)
    omega

#print axioms bounds
end UnitarySevenBudget
