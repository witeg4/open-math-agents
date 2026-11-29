import OMAReductions.R_Erdos1052_erdos_1052_R1
import SeedCapacity

/-! Apply the three-adic and prime-order results to the original unitary-perfect predicate. -/
namespace OddThreeBudget
theorem from_perfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : Balanced n :=
  ⟨OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h,h.2⟩

theorem odd_perfect_capacity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (padicValNat 2 n)) :
    1 + padicValNat 3 (padicValNat 2 n) + (indices (padicValNat 2 n)).card ≤
      n.factorization 3 + (even_components n).card := aggregate (from_perfect h) odd

#print axioms odd_perfect_capacity
end OddThreeBudget
