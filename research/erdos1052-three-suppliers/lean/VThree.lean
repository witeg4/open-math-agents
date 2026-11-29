import Loads
namespace MultiSupplier
open Finset

theorem nine_of_cube {q : ℕ} (res : q%3=2) : 9∣q^3+1 := by
  have form : q=3*(q/3)+2 := by omega
  let k:=q/3
  change q=3*k+2 at form
  refine ⟨3*k^3+6*k^2+4*k+1,?_⟩
  rw [form]; ring

theorem three_budget {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) (T : Finset ℕ)
    (inN : T⊆n.primeFactors) (use : ∀ q∈T,q%3=2 ∧ n.factorization q%6=3) :
    2*T.card≤n.factorization 3 := by
  classical
  have nine {q : ℕ} (qm : q∈T) : 3^2∣comp n q := by
    obtain ⟨res,ex⟩ := use q qm
    let k:=(n.factorization q)/6
    have form : n.factorization q=3*(2*k+1) := by dsimp [k]; omega
    have odd : Odd (2*k+1) := ⟨k,rfl⟩
    have step := odd.nat_add_dvd_pow_add_pow (x:=q^3) (y:=1)
    change (3:ℕ)^2 ∣ 1+q^n.factorization q
    rw [show (3:ℕ)^2=9 by decide,form,pow_mul,Nat.add_comm 1]
    apply Nat.dvd_trans (nine_of_cube res)
    simpa only [one_pow] using step
  have sub : T⊆sources n 3 := by
    intro q qm
    exact mem_filter.mpr ⟨inN qm,(dvd_pow_self 3 (by decide : 2≠0)).trans (nine qm)⟩
  have boundary : ∑ q∈T,(comp n q).factorization 3 ≤ ∑ q∈sources n 3,(comp n q).factorization 3 :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [total unit (by decide : 3≠2)] at boundary
  have units : ∑ _q∈T,2 ≤ ∑ q∈T,(comp n q).factorization 3 :=
    sum_le_sum (fun _ qm => (Nat.prime_three.pow_dvd_iff_le_factorization (by simp [comp])).mp (nine qm))
  simpa [Nat.mul_comm] using units.trans boundary
#print axioms three_budget
end MultiSupplier
