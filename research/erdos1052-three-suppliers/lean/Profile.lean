import Loads
import Spacing

namespace MultiSupplier
open Finset

theorem profile {n q p b r : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) (qp : q.Prime)
    (qlo : 5≤q) (pm : p∈n.primeFactors) (bm : b∈n.primeFactors) (rm : r∈n.primeFactors)
    (ps : n.factorization p=1) (bs : n.factorization b=1) (re : n.factorization r≠1)
    (pb : p<b) (d1 : 2*q∣p+1) (d2 : 2*q∣b+1) (d3 : q∣comp n r) :
    6*q≤b+1 ∧ (q%3=2 → 4*q≤p+1) ∧
    3≤n.factorization q ∧ 3≤(sources n q).card ∧
    (n.factorization q=3 →
      sources n q={p,b,r} ∧ ∀ x∈sources n q,¬q^2∣comp n x) ∧
    (4≤n.factorization q → 4≤(sources n q).card ∨
      ((sources n q).card=3 ∧ ∃ x∈sources n q,q^2∣comp n x)) := by
  classical
  have odd : q≠2 := by omega
  have spacing := MultiSpacing.six qp qlo (Nat.prime_of_mem_primeFactors pm)
    (Nat.prime_of_mem_primeFactors bm) pb d1 d2
  have pr : p≠r := by rintro rfl; exact re ps
  have br : b≠r := by rintro rfl; exact re bs
  have psrc : p∈sources n q := by
    apply mem_filter.mpr ⟨pm,?_⟩
    simpa [comp,ps,Nat.add_comm] using (dvd_mul_left q 2).trans d1
  have bsrc : b∈sources n q := by
    apply mem_filter.mpr ⟨bm,?_⟩
    simpa [comp,bs,Nat.add_comm] using (dvd_mul_left q 2).trans d2
  have rsrc : r∈sources n q := mem_filter.mpr ⟨rm,d3⟩
  have sub : ({p,b,r}:Finset ℕ)⊆sources n q := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  have card : ({p,b,r}:Finset ℕ).card=3 := by simp [pr,br,pb.ne]
  have count := card_le_card sub
  rw [card] at count
  have exp := count_le unit qp odd
  refine ⟨spacing.1,spacing.2,count.trans exp,count,?_,?_⟩
  · intro cube
    refine ⟨(eq_of_subset_of_card_le sub (by omega)).symm,?_⟩
    intro x xm sq
    have := extra_if_square unit qp odd xm sq
    omega
  · intro large
    by_cases four : 4≤(sources n q).card
    · exact Or.inl four
    · right
      refine ⟨by omega,?_⟩
      rcases square_or_exact unit qp odd with sq|same
      · exact sq
      · omega
#print axioms profile
end MultiSupplier
