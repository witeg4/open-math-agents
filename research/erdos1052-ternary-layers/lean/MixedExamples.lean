import MixedPaths

namespace MixedSeedPaths
open Finset TernaryPrimePath

/-- An explicit pair of least-hit indices excludes every odd multiple in each coordinate. -/
theorem rectangle {n a e q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (apos : 0<a) (epos : 0<e)
    (ah : ∃ k,n.factorization 2=a*(2*k+1)) (eh : ∃ k,n.factorization 3=e*(2*k+1))
    (left : Path 2 a q) (right : Path 3 e q) : False := by
  have mulpos {z : ℕ} (hz : 0<z) (k : ℕ) : 0<z*(2*k+1) := Nat.mul_pos hz (by omega)
  obtain ⟨ka,hka⟩ := ah
  obtain ⟨ke,hke⟩ := eh
  have a2 : 0<n.factorization 2 := hka ▸ mulpos apos ka
  have e3 : 0<n.factorization 3 := hke ▸ mulpos epos ke
  let m : Model e n := ⟨unit,rep,e3,ke,hke⟩
  have two : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    exact a2.ne'
  exact disjoint m ⟨two,ka,hka⟩ ⟨ternary_member m,ke,hke⟩ left right

theorem six_four {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ha : ∃ k,n.factorization 2=6*(2*k+1))
    (he : ∃ k,n.factorization 3=4*(2*k+1)) : False := by
  have binary : Path 2 6 13 := Path.seed (by norm_num1) (by decide) (by decide)
  have ternary : Path 3 4 41 := Path.seed (by norm_num1) (by decide) (by decide)
  exact rectangle unit rep (by decide) (by decide) ha he
    (Path.next (q:=7) binary (by norm_num1) (by decide) (by decide))
    (Path.next ternary (by norm_num1) (by decide) (by decide))

theorem oneSeventyThree_five {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ha : ∃ k,n.factorization 2=173*(2*k+1))
    (he : ∃ k,n.factorization 3=5*(2*k+1)) : False := by
  have binary : Path 2 173 4153 := Path.seed (by norm_num1) (by decide) (by decide +kernel)
  have ternary : Path 3 5 61 := Path.seed (by norm_num1) (by decide) (by decide)
  exact rectangle unit rep (by decide) (by decide) ha he
    (Path.next (q:=31) binary (by norm_num1) (by decide) (by decide))
    (Path.next ternary (by norm_num1) (by decide) (by decide))

#print axioms six_four
#print axioms oneSeventyThree_five
end MixedSeedPaths
