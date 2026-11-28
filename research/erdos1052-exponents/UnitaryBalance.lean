import UnitaryExponent
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Restrictions on prime-power exponents in the unitary-divisor balance.
The product identity is due to the event's merged reduction by adammcarter. -/
namespace UnitaryBalance
open Finset

def sources (n q : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p ↦ q∣p^n.factorization p+1

theorem source_budget {n q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (odd : Odd q) :
    (∑ p ∈ sources n q, (1+padicValNat q (n.factorization p))) ≤ n.factorization q := by
  have nq2 : q≠2 := by rintro rfl; norm_num at odd
  have qnot : ¬q∣2 := fun h ↦ nq2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq.ne_one)
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect
  have eq := congrArg (fun x : ℕ ↦ x.factorization q) bal
  rw [Nat.factorization_prod_apply (fun p _ ↦ (by positivity : 1+p^n.factorization p≠0)),
      Nat.factorization_mul (by decide : 2≠0) perfect.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd qnot,zero_add] at eq
  rw [← eq]
  calc
    _ ≤ ∑ p ∈ sources n q, (1+p^n.factorization p).factorization q := by
      apply sum_le_sum
      intro p mem
      obtain ⟨inside,hit⟩ := mem_filter.mp mem
      have hp := Nat.prime_of_mem_primeFactors inside
      have ap := hp.factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors inside)
      have v := UnitaryExponent.successor_valuation hq odd ap.ne' hit
      rw [Nat.factorization_def _ hq]
      rw [Nat.add_comm (p^n.factorization p) 1] at v
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; omega)

theorem component_square {n p q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈n.primeFactors) (hq : q.Prime) (odd : Odd q)
    (exp : q∣n.factorization p) (hit : q∣p^n.factorization p+1) : q^2∣n := by
  let _ : Fact q.Prime := ⟨hq⟩
  have ap := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd perfect.2.ne'
    (Nat.dvd_of_mem_primeFactors pm)
  have ev : 1≤padicValNat q (n.factorization p) :=
    (padicValNat_dvd_iff_le ap.ne').mp (by simpa using exp)
  have mem : p∈sources n q := mem_filter.mpr ⟨pm,hit⟩
  have single := single_le_sum (f:=fun r:ℕ ↦ 1+padicValNat q (n.factorization r))
    (fun _ _ ↦ Nat.zero_le _) mem
  have bound := single.trans (source_budget perfect hq odd)
  rw [Nat.factorization_def _ hq] at bound
  exact (padicValNat_dvd_iff_le perfect.2.ne').mpr (by omega)

theorem common_prime_eq {n p q z : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=z)
    (pm : p∈n.primeFactors) (hq : q.Prime) (nq : q≠2)
    (g : q∣Nat.gcd (n.factorization p) (p^n.factorization p+1)) : q=z := by
  obtain ⟨exp,hit⟩ := Nat.dvd_gcd_iff.mp g
  exact (only q).mp ⟨hq,nq,component_square perfect pm hq (hq.odd_of_ne_two nq) exp hit⟩

theorem exceptional_gcd_no_odd_prime {n z q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=z)
    (hq : q.Prime) (nq : q≠2) :
    ¬q∣Nat.gcd (n.factorization z) (z^n.factorization z+1) := by
  intro g
  obtain ⟨hz,_,sq⟩ := (only z).mpr rfl
  have zd : z∣n := dvd_trans (by simp) sq
  have zm : z∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,zd,perfect.2.ne'⟩
  have eqz := common_prime_eq perfect only zm hq nq g
  subst q
  have ap := hz.factorization_pos_of_dvd perfect.2.ne' zd
  have first : z∣z^n.factorization z := dvd_pow_self _ ap.ne'
  have last := (Nat.dvd_gcd_iff.mp g).2
  exact hz.not_dvd_one ((Nat.dvd_add_iff_right first).mpr last)

#print axioms source_budget
#print axioms exceptional_gcd_no_odd_prime
private lemma no_four {x a : ℕ} : ¬4∣Nat.gcd a (x^a+1) := by
  intro h
  obtain ⟨b,eq⟩ := h.trans (Nat.gcd_dvd_left ..)
  have even : a=2*(2*b) := by omega
  have hit := h.trans (Nat.gcd_dvd_right ..)
  have asSquare : x^a=(x^(2*b))^2 := by rw [← pow_mul,even]; congr 1; ring
  rw [asSquare] at hit
  have reduced := (ZMod.natCast_eq_zero_iff ..).mpr hit
  push_cast at reduced
  have rule : ∀ v : ZMod 4, v^2+1≠0 := by decide
  exact rule _ reduced

/-- The exceptional odd prime's exponent has precisely the same gcd with
its unitary successor as it has with 2. -/
theorem exceptional_gcd {n z : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=z) :
    Nat.gcd (n.factorization z) (z^n.factorization z+1) = Nat.gcd (n.factorization z) 2 := by
  let e := n.factorization z
  let G := Nat.gcd e (z^e+1)
  obtain ⟨hz,z2,_⟩ := (only z).mpr rfl
  have gz : G≠0 := by
    intro h
    have d : G ∣ z^e+1 := Nat.gcd_dvd_right e (z^e+1)
    rw [h,zero_dvd_iff] at d
    omega
  have powers := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) gz (fun {q} prime hit ↦ by
    by_contra ne
    exact exceptional_gcd_no_odd_prime perfect only prime ne hit)
  have four : ¬4∣G := no_four
  have gtwo : G∣2 := by
    let b := G.primeFactorsList.length
    change G=2^b at powers
    have bound : b≤1 := by
      by_contra! large
      apply four
      rw [powers]
      exact pow_dvd_pow 2 large
    rw [powers]
    simpa using pow_dvd_pow 2 bound
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) gtwo
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    have right := Nat.gcd_dvd_right (n.factorization z) 2
    rcases (Nat.dvd_prime Nat.prime_two).mp right with one | two
    · rw [one]; exact one_dvd _
    · rw [two]
      obtain ⟨b,hb⟩ := (hz.odd_of_ne_two z2).pow (n:=n.factorization z)
      exact ⟨b+1,by omega⟩

#print axioms exceptional_gcd

theorem two_exponent_common {n q z : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=z) (hq : q.Prime) (nq : q≠2)
    (qa : q∣padicValNat 2 n) (hit : q∣2^padicValNat 2 n+1) : q=z := by
  by_cases two : 2∣n
  · have pm : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,perfect.2.ne'⟩
    apply common_prime_eq perfect only pm hq nq
    rw [Nat.factorization_def _ Nat.prime_two]
    exact Nat.dvd_gcd qa hit
  · have no : n.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd two
    rw [Nat.factorization_def _ Nat.prime_two] at no
    rw [no] at hit
    norm_num at hit
    exact (nq ((Nat.dvd_prime Nat.prime_two).mp hit |>.resolve_left hq.ne_one)).elim

/-- Every seed divisor q of 2^b+1 gives a forbidden infinite class for m
when q cannot be the exceptional prime. -/
theorem forbidden_odd_multiple {n z q b v : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=z) (hq : q.Prime) (nq : q≠2)
    (seed : q∣2^b+1) (odd : Odd v) (neq : q≠z) : padicValNat 2 n≠b*(q*v) := by
  intro eq
  apply neq
  apply two_exponent_common perfect only hq nq
  · rw [eq]; exact dvd_mul_of_dvd_right (dvd_mul_right q v) b
  · rw [eq,pow_mul]
    have odd' := (hq.odd_of_ne_two nq).mul odd
    exact seed.trans (by simpa only [one_pow] using odd'.nat_add_dvd_pow_add_pow (2^b) 1)

/-- With z<2100 this gives, for example, every odd multiple of 35503. -/
theorem not_odd_multiple_35503 {n z v : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=z) (hz : z<2100) (odd : Odd v) :
    padicValNat 2 n≠35503*v := by
  have H := forbidden_odd_multiple (q:=2731) (b:=13) perfect only
    (by norm_num) (by decide) (by norm_num) odd (by omega)
  simpa [← Nat.mul_assoc] using H

#print axioms not_odd_multiple_35503

end UnitaryBalance
