import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3
import Classes
import Envelope
import Cardinality
import Intervals
import Powers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R2
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

private theorem simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hn : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have := hp.factorization_pos_of_dvd h.2.ne' hd
  have := mt (hp.pow_dvd_iff_le_factorization h.2.ne').mpr hn
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657, 341114881, 170557441, 730882049, 4513793} : Finset ℕ), p^2 ∣ n) →
    4 ≤ S.card → S.card ≤ 44 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657, 341114881, 170557441, 730882049, 4513793} : Finset ℕ), p^2 ∣ n) →
    S.card=3 →
    (∃ r y : ℕ, S={65537,r,y} ∧ y≠65537 ∧ y≠r ∧
      ((n.factorization 65537%256=128 ∧ r=14379237889 ∧ 3310≤y ∧ y≤40421) ∨
       (n.factorization 65537%1024=512 ∧ r=70657 ∧ 3472≤y ∧ y≤94465) ∨
       (n.factorization 65537%2048=1024 ∧ r=341114881 ∧ 3310≤y ∧ y≤40425) ∨
       (n.factorization 65537%2048=1024 ∧ r=170557441 ∧ 3310≤y ∧ y≤40430)) ∧
      16∣n.factorization r ∧ (r=70657 → 32∣n.factorization r) ∧
      (r=170557441 → 64∣n.factorization r)) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF hlo hthree hnamed
  by_cases big : 4 ≤ S.card
  · have cap := EightSupport.size (fun z m => (hl z m).2) hw hy
    exact (hA n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF hlo hthree hnamed big cap).trans (le_max_left _ _)
  have card : S.card=3 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge big)) hthree
  have fm : 65537∈S := (hS _).mpr ⟨by norm_num,by decide,hF⟩
  have fp : Nat.Prime 65537 := by norm_num
  have fd := (dvd_pow_self 65537 (by decide : 2≠0)).trans hF
  have mem {p : ℕ} (pr : p.Prime) (pd : p∣n) : p∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,pd,hn.2.ne'⟩
  have small {p : ℕ} (pr : p.Prime) (h2 : p≠2) (lt : p<128) : ¬p^2∣n := by
    intro d
    exact (not_le_of_gt lt) (hl _ ((hS _).mpr ⟨pr,h2,d⟩)).1
  have s3 := small (by decide : Nat.Prime 3) (by decide) (by decide)
  have s5 := small (by decide : Nat.Prime 5) (by decide) (by decide)
  have e5 := simple hn (by decide) h5 s5
  have e19 := simple hn (by decide) h19 (small (by decide) (by decide) (by decide))
  have sat3 (p : ℕ) (pp : p.Prime) (hd : p∣n) (ne : p≠5) : ¬3∣p^n.factorization p+1 :=
    collision hn (mem pp hd) (mem (by decide) h5) ne e5 (by decide) (by decide) s3 (by decide)
  have sat5 := collision hn (mem fp fd) (mem (by decide) h19) (by decide) e19
    (by decide : Nat.Prime 5) (by decide) s5 (by decide)
  have ban (q : ℕ) (qp : q.Prime) (u : q<2100)
      (bad : ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) :
      ¬q∣n := fun d => bad (hlist _ qp d u)
  have c := EightClasses.classify hn hS fm card hy hlo ban sat3 sat5
  refine (hB n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF hlo hthree hnamed card ?_).trans (le_max_right A B)
  rcases c with ⟨e,m⟩|⟨e,m⟩|⟨e,m|m⟩
  · obtain ⟨y,yw,yr,eqn⟩ := EightEnvelope.third fm m (by decide) card
    have ym : y∈S := by simp [eqn]
    have yp : 5<y := lt_of_lt_of_le (by decide : 5<128) (hl y ym).1
    have bounds := EightIntervals.interval (l:=3309) (u:=40422) yr.symm (by decide) yw.symm eqn yp
      (by decide) (by decide) (by decide) hw hy (by norm_num) (by norm_num)
    have hi : y≤40421 := Nat.le_of_lt_succ bounds.2
    have pows := EightPowers.multiplicity hn hS m eqn (hi.trans (by decide)) ban sat3 (by decide)
    exact ⟨14379237889,y,eqn,yw,yr,Or.inl (⟨e,rfl,bounds.1,hi⟩),pows⟩
  · obtain ⟨y,yw,yr,eqn⟩ := EightEnvelope.third fm m (by decide) card
    have ym : y∈S := by simp [eqn]
    have yp : 5<y := lt_of_lt_of_le (by decide : 5<128) (hl y ym).1
    have bounds := EightIntervals.interval (l:=3471) (u:=94466) yr.symm (by decide) yw.symm eqn yp
      (by decide) (by decide) (by decide) hw hy (by norm_num) (by norm_num)
    have hi : y≤94465 := Nat.le_of_lt_succ bounds.2
    have pows := EightPowers.multiplicity hn hS m eqn (hi.trans (by decide)) ban sat3 (by decide)
    exact ⟨70657,y,eqn,yw,yr,Or.inr (Or.inl (⟨e,rfl,bounds.1,hi⟩)),pows⟩
  · obtain ⟨y,yw,yr,eqn⟩ := EightEnvelope.third fm m (by decide) card
    have ym : y∈S := by simp [eqn]
    have yp : 5<y := lt_of_lt_of_le (by decide : 5<128) (hl y ym).1
    have bounds := EightIntervals.interval (l:=3309) (u:=40426) yr.symm (by decide) yw.symm eqn yp
      (by decide) (by decide) (by decide) hw hy (by norm_num) (by norm_num)
    have hi : y≤40425 := Nat.le_of_lt_succ bounds.2
    have pows := EightPowers.multiplicity hn hS m eqn (hi.trans (by decide)) ban sat3 (by decide)
    exact ⟨341114881,y,eqn,yw,yr,Or.inr (Or.inr (Or.inl (⟨e,rfl,bounds.1,hi⟩))),pows⟩
  · obtain ⟨y,yw,yr,eqn⟩ := EightEnvelope.third fm m (by decide) card
    have ym : y∈S := by simp [eqn]
    have yp : 5<y := lt_of_lt_of_le (by decide : 5<128) (hl y ym).1
    have bounds := EightIntervals.interval (l:=3309) (u:=40431) yr.symm (by decide) yw.symm eqn yp
      (by decide) (by decide) (by decide) hw hy (by norm_num) (by norm_num)
    have hi : y≤40430 := Nat.le_of_lt_succ bounds.2
    have pows := EightPowers.multiplicity hn hS m eqn (hi.trans (by decide)) ban sat3 (by decide)
    exact ⟨170557441,y,eqn,yw,yr,Or.inr (Or.inr (Or.inr (⟨e,rfl,bounds.1,hi⟩))),pows⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R2
