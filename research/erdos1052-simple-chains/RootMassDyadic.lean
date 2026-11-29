import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib

namespace RootMassDyadic
open Finset
open OMA.R_Erdos1052_erdos_1052_R2

theorem partial_abundance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {P : Finset ℕ}
    (hP : P⊆n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)) :
    (∏ p∈P,(p+1)) ≤ 2 * ∏ p∈P,p := by
  classical
  let f := fun p : ℕ => p^n.factorization p
  let D := n.primeFactors \ P
  have sub : P⊆n.primeFactors := fun _ h => (mem_filter.mp (hP h)).1
  have dc : 0 < ∏ p∈D,f p := prod_pos (fun p hp => pow_pos
    (Nat.pos_of_mem_primeFactors (mem_sdiff.mp hp).1) _)
  have f1 (p) (hp : p∈P) : f p=p := by simp [f,(mem_filter.mp (hP hp)).2.2]
  have base : (∏ p∈P,f p) = ∏ p∈P,p := prod_congr rfl f1
  have shift : (∏ p∈P,(1+f p))=∏ p∈P,(p+1) :=
    prod_congr rfl (fun p hp => by rw [f1 p hp,Nat.add_comm])
  have total : (∏ p∈D,(1+f p))*(∏ p∈P,(p+1)) = 2*n := by
    rw [←shift,show D=n.primeFactors\P from rfl,prod_sdiff sub]
    exact (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have valn : (∏ p∈D,f p)*(∏ p∈P,p) = n := by
    rw [←base,show D=n.primeFactors\P from rfl,prod_sdiff sub]
    exact Nat.prod_factorization_pow_eq_self hn.2.ne'
  have left : (∏ p∈D,f p) ≤ ∏ p∈D,(1+f p) :=
    prod_le_prod' (fun _ _ => by omega)
  apply Nat.le_of_mul_le_mul_left _ dc
  calc
    (∏ p∈D,f p)*(∏ p∈P,(p+1)) ≤ _ := Nat.mul_le_mul_right _ left
    _ = 2*n := total
    _ = (∏ p∈D,f p)*(2*∏ p∈P,p) := by rw [←valn]; ring

/-- Local capacity of any family of simple suppliers and disjoint odd prime targets. -/
theorem root_capacity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P U : Finset ℕ)
    (hP : P⊆n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
    (dis : Disjoint P U) (oddU : ∀ u∈U, u.Prime ∧ u≠2)
    (supply : ∀ u∈U, ∃ p∈P, u∣p+1) :
    let I := P.filter (fun q => ∃ p∈P, q∣p+1)
    (∏ p∈P,2^(p+1).factorization 2)*(∏ q∈U,q) ≤ 2*(∏ p∈P\I,p) := by
  classical
  intro I
  let weight := fun p : ℕ => 2^(p+1).factorization 2
  let half := fun p : ℕ => (p+1)/weight p
  have pp {p} (h : p∈P) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp (hP h)).1,(mem_filter.mp (hP h)).2.1⟩
  have halve (p : ℕ) : weight p*half p=p+1 :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd (p+1) 2)
  have prodHalf : (∏ p∈P,weight p) * (∏ p∈P,half p) = ∏ p∈P,(p+1) := by
    rw [←prod_mul_distrib]
    exact prod_congr rfl (fun p _ => halve p)
  have ip : I ⊆ P := filter_subset _ _
  have both {q} (hq : q∈I∪U) : (q.Prime ∧ q≠2) ∧ ∃ p∈P,q∣p+1 := by
    rcases mem_union.mp hq with hi|hu
    · exact ⟨pp (ip hi),(mem_filter.mp hi).2⟩
    · exact ⟨oddU q hu,supply q hu⟩
  have each {q} (hq : q∈I∪U) : q∣∏ p∈P,half p := by
    obtain ⟨⟨pr,odd⟩,p,hp,d⟩ := both hq
    have not2 : ¬q∣2 := by
      intro d2
      exact odd (((Nat.dvd_prime Nat.prime_two).mp d2).resolve_left pr.ne_one)
    rw [←halve p] at d
    exact dvd_trans ((pr.dvd_mul.mp d).resolve_left (fun dw => not2 (pr.dvd_of_dvd_pow dw))) (dvd_prod_of_mem half hp)
  have disI : Disjoint I U := dis.mono_left ip
  have d := prod_primes_dvd (∏ p∈P,half p) (fun q hq => (both hq).1.1.prime)
    (fun q hq => each hq)
  rw [prod_union disI] at d
  have positiveHalf : 0 < ∏ p∈P,half p := prod_pos (fun p hp => by
    have eq := halve p
    by_contra! z
    have : half p=0 := by omega
    simp [this] at eq)
  have positiveI : 0 < ∏ p∈I,p := prod_pos (fun p hp => (pp (ip hp)).1.pos)
  have raw := (Nat.mul_le_mul_left ((∏ p∈P,2^(p+1).factorization 2)) (Nat.le_of_dvd positiveHalf d)).trans
    (prodHalf.le.trans (partial_abundance hn hP))
  have whole : (∏ p∈P\I,p)*(∏ p∈I,p)=∏ p∈P,p := prod_sdiff ip
  rw [←whole] at raw
  apply Nat.le_of_mul_le_mul_left _ positiveI
  dsimp only [weight] at *
  nlinarith only [raw]

#print axioms root_capacity
end RootMassDyadic
