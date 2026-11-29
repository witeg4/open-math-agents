import Profile
import Companion
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace MultiSupplier
open Finset

/-- When the 3-adic budget is at most two, an eligible cube 2 modulo 3
forces a third repeated odd prime, of even exponent and also 2 modulo 3. -/
theorem companion_of_profile {n q p b r : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (qm : q∈n.primeFactors) (lo : 5≤q) (res : q%3=2) (cube : n.factorization q=3)
    (budget : n.factorization 3≤2) (pm : p∈n.primeFactors) (bm : b∈n.primeFactors) (rm : r∈n.primeFactors)
    (p2 : p≠2) (b2 : b≠2) (r2 : r≠2) (ps : n.factorization p=1)
    (bs : n.factorization b=1) (re : n.factorization r≠1) (pb : p<b)
    (d1 : 2*q∣p+1) (d2 : 2*q∣b+1) (d3 : q∣comp n r) :
    n.factorization 3=2 ∧ Even (n.factorization 2) ∧ ∃ z∈n.primeFactors,
      z≠2 ∧ z≠q ∧ z%3=2 ∧ Even (n.factorization z) ∧ 2≤n.factorization z ∧ z∣comp n 2 := by
  have prof := profile unit (Nat.prime_of_mem_primeFactors qm) lo pm bm rm ps bs re pb d1 d2 d3
  have s := (prof.2.2.2.2.1 cube).1
  have binary := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect unit,unit.2.ne'⟩
  have no : ¬q∣comp n 2 := by
    intro d
    have inc : 2∈sources n q := mem_filter.mpr ⟨binary,d⟩
    rw [s] at inc
    simp [p2.symm,b2.symm,r2.symm] at inc
  have row := three_row (e:=3) res (by decide)
  rw [Nat.prime_three.factorization_self] at row
  have first := Nat.prime_three.factorization_pos_of_dvd (show q+1≠0 by omega) (show 3∣q+1 by omega)
  have div : comp n q∣2*n := by
    obtain ⟨pos,bal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect unit
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod pos.ne'] at bal
    rw [←bal]
    exact dvd_prod_of_mem (comp n) qm
  have h := (Nat.factorization_le_iff_dvd (by simp [comp]) (by have := unit.2; omega)).mpr div 3
  simp only [comp,cube,Nat.factorization_mul (by decide : (2:ℕ)≠0) unit.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization,Finsupp.single_apply,if_neg (by decide : (2:ℕ)≠3),zero_add] at h
  exact ⟨by omega,companion unit qm lo res cube budget binary no⟩
#print axioms companion_of_profile
end MultiSupplier
