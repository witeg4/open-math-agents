import CyclotomicEight
import SpecialBudget
import ThreeIndex

/-! A uniform bound on the number of distinct prime factors of the dyadic exponent. -/
namespace SpecialAll
open Polynomial Finset UnitaryBalance
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main

theorem order_good {n e q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=3)
    (odd : Odd (padicValNat 2 n)) (q3 : q≠3)
    (em : e∣padicValNat 2 n) (prime : q.Prime) (q2 : q≠2)
    (factor : (q:ℤ)∣(cyclotomic (2*e) ℤ).eval 2) :
    2*e = orderOf (2 : ZMod q) := by
  let _ : Fact q.Prime := ⟨prime⟩
  have bad : ¬q∣2*e := by
    intro h
    rcases prime.dvd_mul.mp h with d|d
    · exact q2 (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left prime.ne_one)
    · have eq := two_exponent_common perfect only prime q2 (d.trans em) (UnitaryCyclo.reaches_seed odd em factor)
      exact q3 eq
  let _ : NeZero ((2*e:ℕ):ZMod q) := ⟨fun z ↦ bad ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  apply IsPrimitiveRoot.eq_orderOf
  apply Polynomial.isRoot_cyclotomic_iff.mp
  change (cyclotomic (2*e) (ZMod q)).eval 2=0
  have lift := Polynomial.eval_intCast_map (Int.castRingHom (ZMod q)) (cyclotomic (2*e) ℤ) 2
  rw [Polynomial.map_cyclotomic_int] at lift
  simpa using lift.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr factor)

theorem all_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (odd : Odd (padicValNat 2 n)) :
    2^(padicValNat 2 n).primeFactors.card ≤ n.factorization 3+1 := by
  classical
  have hn := h.2.ne'
  have hs : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    by_contra ne
    exact r3 ((only r).mp ⟨pr,r2,(pr.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
  have three : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (show 3∣3^2 by decide).trans ((only 3).mpr rfl).2.2, hn⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h three (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let m := padicValNat 2 n
  let A := m.primeFactors
  let D := A.powerset.erase {3}
  let R := (2^m+1).primeFactors.filter (fun q => q≠3 ∧ q%8=3)
  have cap : R.card+1 ≤ n.factorization 3 := by
    apply SpecialBudget.capacity hP (by simp) E odd
    intro q hq
    obtain ⟨pf,q3,mod⟩ := mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors pf,q3,mod,Nat.dvd_of_mem_primeFactors pf⟩
  let index (S : ↥D) := ∏ p∈S.val,p
  have sub (S : ↥D) : S.val⊆A := mem_powerset.mp (mem_of_mem_erase S.property)
  have subs (S : ↥D) : S.val⊆m.primeFactors :=
    sub S
  have pr (S : ↥D) : ∀ p∈S.val, p.Prime ∧ p≠2 := by
    intro p hp
    have mem := subs S hp
    have dv : p∣m := Nat.dvd_of_mem_primeFactors mem
    refine ⟨Nat.prime_of_mem_primeFactors mem,?_⟩
    intro eq
    rw [eq] at dv
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dv)
  have uniqueSet (S : ↥D) : (index S).primeFactors=S.val :=
    Nat.primeFactors_prod fun p hp => (pr S p hp).1
  have dm (S : ↥D) : index S∣m :=
    (prod_dvd_prod_of_subset S.val m.primeFactors id (subs S)).trans (Nat.prod_primeFactors_dvd m)
  have threeCase (S : ↥D) (hit : (3:ℤ)∣CyclotomicEight.value (index S)) : S.val=∅ := by
    have erased := ThreeIndex.erase_empty S.val (fun p hp => (pr S p hp).1) hit
    by_cases mem : 3∈S.val
    · have restore :=  insert_erase mem
      rw [erased] at restore
      exact ((mem_erase.mp S.property).1 (by simpa using restore.symm)).elim
    · rwa [erase_eq_of_notMem mem] at erased
  have witness (S : ↥D) : ∃ q : ℕ, q∈insert 3 R ∧
      q.Prime ∧ q≠2 ∧ (q:ℤ)∣CyclotomicEight.value (index S) := by
    obtain ⟨q,qp,dv,mod⟩ := CyclotomicEight.special odd (dm S) (CyclotomicEight.squarefree_residue _ (pr S))
    refine ⟨q,?_,qp,by omega,dv⟩
    by_cases eq : q=3
    · simp [eq]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨qp,UnitaryCyclo.reaches_seed odd (dm S) dv,by positivity⟩,eq,mod⟩)
  let f (S : ↥D) : ↥(insert 3 R) := ⟨(witness S).choose,(witness S).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro S T eq
    have same : (witness S).choose=(witness T).choose := congrArg Subtype.val eq
    obtain ⟨qp,q2,dv⟩ := (witness S).choose_spec.2
    have other := (witness T).choose_spec.2.2.2
    rw [← same] at other
    apply Subtype.ext
    by_cases eq3 : (witness S).choose=3
    · rw [eq3] at dv other
      exact (threeCase S dv).trans (threeCase T other).symm
    · have x := order_good h only odd eq3 (dm S) qp q2 dv
      have y := order_good h only odd eq3 (dm T) qp q2 other
      rw [← uniqueSet S,← uniqueSet T,show index S=index T by omega]
  have sizes : D.card≤(insert 3 R).card := by simpa using Fintype.card_le_of_injective f inj
  have small := sizes.trans ((card_insert_le _ _).trans cap)
  have diff : A.powerset.card≤D.card+1 := by
    by_cases mem : ({3}:Finset ℕ)∈A.powerset
    · have eq := card_erase_add_one mem
      exact eq.symm.le
    · simp [D,erase_eq_of_notMem mem]
  rw [card_powerset] at diff
  exact diff.trans (Nat.add_le_add_right small 1)

#print axioms all_bound
end SpecialAll
