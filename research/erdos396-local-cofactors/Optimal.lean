import ResidueClass
import Reflected
import Progression

namespace WindowOptimal
open Nat Finset

theorem factorial_sum (p k : ℕ) [Fact p.Prime] :
    (∑ i∈range k,padicValNat p (1+i))=padicValNat p k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.factorial_succ,padicValNat.mul (Nat.succ_ne_zero _) (factorial_ne_zero _),
      Nat.add_comm 1 k,Nat.add_comm]

/-- Exact minimum precision for uniform coverage of the negative-one
progression, with an optional reserve of d valuations. -/
theorem negative_one {p k t d : ℕ} (pp : p.Prime) :
    (∀ n : ℕ,k<n → n%(p^t)=p^t-1 →
      (n.descFactorial (k+1)).factorization p+d≤(centralBinom n).factorization p) ↔
      k+1<p^t ∧ padicValNat p (k+1).factorial+d≤t := by
  let : Fact p.Prime := ⟨pp⟩
  let P:=p^t
  have pos : 0<P := pow_pos pp.pos _
  have hr : P-1<P := by omega
  rw [WindowClasses.all_iff pp hr]
  by_cases kr : k<P-1
  · have paid:=WindowReflection.quotient (p:=p) (t:=t) (z:=1) (b:=1) pp (by decide) (by decide)
        (by change 2*1≤P;omega)
    simp only [mul_one,padicValNat_one_right,add_zero] at paid
    have val : padicValNat p (centralBinom (P-1))=t := by
      change padicValNat p (centralBinom (P-1))+padicValNat p (centralBinom 1)=padicValNat p (centralBinom 1)+t at paid
      omega
    have hit : p^t∣(P-1)+1 := by rw [Nat.sub_add_cancel pos]
    have fac:=WindowProgression.reflection (p:=p) (t:=t) (b:=1) pp (by decide) kr
      (by change 1+k<P;omega) hit
    rw [factorial_sum] at fac
    rw [fac,Nat.factorization_def (centralBinom _) pp,val]
    change (k<P-1 ∧ _) ↔ (k+1<P ∧ _)
    omega
  · change (k<P-1 ∧ _) ↔ (k+1<P ∧ _)
    omega

#print axioms negative_one
end WindowOptimal
