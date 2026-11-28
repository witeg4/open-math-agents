import KummerWindow

/-! Offsets sharing low base-p digits inherit their low Kummer carries. -/
namespace KummerOffset
open Finset

/-- If p^a divides n-i, the first a carry positions for doubling n and i
coincide. Only the remaining positions up to log_p(2n) can increase the count. -/
theorem transfer {p n i a : ℕ} (hp : p.Prime) (hi : i<n) (power : p^a∣n-i) :
    padicValNat p (Nat.centralBinom n)+a ≤ padicValNat p (Nat.centralBinom i)+Nat.log p (2*n) := by
  let C (x : ℕ) := (Ico 1 (2*x+1)).filter (fun j => p^j≤2*(x%p^j))
  let L := Nat.log p (2*n)
  have maxA : a ≤ L := Nat.le_log_of_pow_le hp.one_lt
    ((Nat.le_of_dvd (Nat.sub_pos_of_lt hi) power).trans (by omega))
  have sub : C n⊆C i ∪ Ioc a L := by
    intro j hj
    obtain ⟨range,carry⟩ := mem_filter.mp hj
    have pos := (mem_Ico.mp range).1
    by_cases low : j≤a
    · have dv := (pow_dvd_pow p low).trans power
      have eq : n%p^j=i%p^j := ((Nat.modEq_iff_dvd' hi.le).mpr dv).symm
      rw [eq] at carry
      have top : p^j≤2*i := carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le ..))
      have jle := (Nat.le_log_of_pow_le hp.one_lt top).trans (Nat.log_le_self ..)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨pos,by omega⟩,carry⟩)
    · have top : p^j≤2*n := carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le ..))
      exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,Nat.le_log_of_pow_le hp.one_lt top⟩)
  have count := (card_le_card sub).trans (card_union_le ..)
  rw [Nat.card_Ioc] at count
  rw [KummerWindow.carries _ _ hp,KummerWindow.carries _ _ hp]
  change (C n).card+a ≤ (C i).card+L
  omega

/-- The total valuation demanded by any positive divisor of the central
binomial coefficient competes with the low digits already fixed by the offset. -/
theorem divisor_budget {p n i a d : ℕ} (hp : p.Prime) (hi : i<n) (power : p^a∣n-i)
    (div : d∣Nat.centralBinom n) :
    padicValNat p d+a ≤ padicValNat p (Nat.centralBinom i)+Nat.log p (2*n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have dn : d≠0 := (Nat.pos_of_dvd_of_pos div (Nat.centralBinom_pos n)).ne'
  have pd : p^(padicValNat p d)∣d := (padicValNat_dvd_iff_le dn).mpr le_rfl
  have lim := (padicValNat_dvd_iff_le (Nat.centralBinom_pos n).ne').mp (pd.trans div)
  exact (Nat.add_le_add_right lim a).trans (transfer hp hi power)

theorem block_budget {p n k i a : ℕ} (hp : p.Prime) (kn : k<n) (ik : i≤k) (power : p^a∣n-i)
    (div : n.descFactorial (k+1)∣n.centralBinom) :
    (∑ j∈range (k+1),padicValNat p (n-j))+a ≤ padicValNat p i.centralBinom+Nat.log p (2*n) := by
  have lim := divisor_budget hp (by omega : i<n) power div
  have nz : ∀ j∈range (k+1), n-j≠0 := by
    intro j hj
    have := mem_range.mp hj
    omega
  rw [Nat.descFactorial_eq_prod_range,← Nat.factorization_def _ hp,
    Nat.factorization_prod nz,Finsupp.finset_sum_apply] at lim
  simpa only [Nat.factorization_def _ hp] using lim

#print axioms transfer
#print axioms divisor_budget
#print axioms block_budget
end KummerOffset
