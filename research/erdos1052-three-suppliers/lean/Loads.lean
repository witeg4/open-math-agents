import OMAReductions.R_Erdos1052_erdos_1052_R2

namespace MultiSupplier
open Finset
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

def comp (n p : ℕ) := 1+p^n.factorization p
def sources (n q : ℕ) := n.primeFactors.filter (fun p => q∣comp n p)

theorem total {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (odd : q≠2) :
    ∑ p∈sources n q,(comp n p).factorization q=n.factorization q := by
  classical
  obtain ⟨pos,prod⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [sum_udiv_eq_prod pos.ne'] at prod
  have eqn := congrArg (fun v : ℕ => v.factorization q) prod
  have nz (p : ℕ) : comp n p≠0 := by simp [comp]
  change (∏ p∈n.primeFactors,comp n p).factorization q=(2*n).factorization q at eqn
  have full : ∑ p∈n.primeFactors,(comp n p).factorization q=n.factorization q := by
    simpa only [Nat.factorization_prod_apply (fun p _ => nz p),
      Nat.factorization_mul (by decide : (2:ℕ)≠0) pos.ne',Finsupp.add_apply,
      Nat.prime_two.factorization,Finsupp.single_apply,if_neg (Ne.symm odd),zero_add] using eqn
  rw [←full]
  apply sum_subset (filter_subset ..)
  intro x xm absent
  exact Nat.factorization_eq_zero_of_not_dvd (fun d => absent (mem_filter.mpr ⟨xm,d⟩))

theorem pos {n q x : ℕ} (pr : q.Prime) (xm : x∈sources n q) : 1≤(comp n x).factorization q :=
  pr.factorization_pos_of_dvd (by simp [comp]) (mem_filter.mp xm).2

theorem count_le {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pr : q.Prime) (odd : q≠2) :
    (sources n q).card≤n.factorization q := by
  rw [←total h odd]
  simpa using (sum_le_sum (f:=fun _ : ℕ => 1) (g:=fun x => (comp n x).factorization q)
    (s:=sources n q) (fun _ xm => pos pr xm))

theorem square_or_exact {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pr : q.Prime) (odd : q≠2) :
    (∃ x∈sources n q,q^2∣comp n x) ∨ (sources n q).card=n.factorization q := by
  classical
  by_cases sq : ∃ x∈sources n q,q^2∣comp n x
  · exact Or.inl sq
  right
  rw [←total h odd]
  have one (x : ℕ) (xm : x∈sources n q) : (comp n x).factorization q=1 := by
    have lo := pos pr xm
    have hi : ¬2≤(comp n x).factorization q := fun big =>
      sq ⟨x,xm,(pr.pow_dvd_iff_le_factorization (by simp [comp])).mpr big⟩
    omega
  simp [sum_congr rfl one]

theorem extra_if_square {n q x : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pr : q.Prime) (odd : q≠2) (xm : x∈sources n q) (sq : q^2∣comp n x) :
    (sources n q).card+1≤n.factorization q := by
  have extra := (pr.pow_dvd_iff_le_factorization (by simp [comp])).mp sq
  have other : ((sources n q).erase x).card≤∑ v∈(sources n q).erase x,(comp n v).factorization q := by
    simpa using (sum_le_sum (f:=fun _ : ℕ => 1) (g:=fun y => (comp n y).factorization q)
      (s:=(sources n q).erase x) (fun _ m => pos pr (mem_of_mem_erase m)))
  have whole := sum_erase_add (sources n q) (fun v => (comp n v).factorization q) xm
  rw [total h odd] at whole
  rw [card_erase_of_mem xm] at other
  have nonempty := card_pos.mpr ⟨x,xm⟩
  omega
#print axioms extra_if_square
end MultiSupplier
