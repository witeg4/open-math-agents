import SpecialAll
import UnifiedSpecialBudget

/-! The six forced factors already spend three powers of three when the exceptional exponent is eleven. -/
namespace ElevenSpecial
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main

theorem count_exact {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (odd : Odd (padicValNat 2 n)) :
    ∀ limit : ℕ, ((2^(padicValNat 2 n)+1).primeFactors.filter (fun q => q≠3 ∧ q%8=3)).card+1≤limit →
    2^(padicValNat 2 n).primeFactors.card ≤ limit+(if 3∣padicValNat 2 n then 1 else 0) := by
  classical
  intro limit capacity
  let m := padicValNat 2 n
  let A := m.primeFactors
  let D := A.powerset.erase {3}
  let R := (2^m+1).primeFactors.filter (fun q => q≠3 ∧ q%8=3)
  have cap : R.card+1≤limit := capacity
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
    · have x := SpecialAll.order_good h only odd eq3 (dm S) qp q2 dv
      have y := SpecialAll.order_good h only odd eq3 (dm T) qp q2 other
      rw [← uniqueSet S,← uniqueSet T,show index S=index T by omega]
  have sizes : D.card≤(insert 3 R).card := by simpa using Fintype.card_le_of_injective f inj
  have small := sizes.trans ((card_insert_le _ _).trans cap)
  have nz : m≠0 := by intro z; change Odd m at odd; rw [z] at odd; simp at odd
  by_cases dv : 3∣m
  · have mem : ({3}:Finset ℕ)∈A.powerset := mem_powerset.mpr (singleton_subset_iff.mpr
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,dv,nz⟩))
    have eq : D.card+1=A.powerset.card := card_erase_add_one mem
    rw [card_powerset] at eq
    change 2^A.card ≤ limit+(if 3∣m then 1 else 0)
    rw [if_pos dv,← eq]
    omega
  · have outside : ({3}:Finset ℕ)∉A.powerset := by
      intro mem
      exact dv (Nat.dvd_of_mem_primeFactors (singleton_subset_iff.mp (mem_powerset.mp mem)))
    have eq : D=A.powerset := erase_eq_of_notMem outside
    rw [eq,card_powerset] at small
    change 2^A.card ≤ limit+(if 3∣m then 1 else 0)
    rw [if_neg dv,Nat.add_zero]
    exact small


/-- The six-factor cancellation is due to studer (#35627) and drdedge (#42672). -/
lemma remove_fixed {a : ℕ} {P : Finset ℕ}
    (primeP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
        2^(a+1)*3^11*(∏ p ∈ P, p)) :
    let Q := P \ {7,17,67,83,331,661}
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) := by
  obtain ⟨follow, _, _, _, _, _, start, _⟩ :=
    facts primeP (prime_dvd_prime_pow (e := 11) Nat.prime_three) bal
  have h67 := start 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := start 661 (by norm_num) (by decide) (by decide) (by decide)
  have h17 := follow 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  have h331 := follow 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := follow 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have h7 := follow 7 (by norm_num) (by decide) (by decide) 83 h83 (by decide)
  let K : Finset ℕ := {7,17,67,83,331,661}
  have sub : K ⊆ P := by simp [K, Finset.insert_subset_iff, h7, h17, h67, h83, h331, h661]
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) sub,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) sub] at bal
  have num : (∏ p ∈ K, (p+1)) = 180778493952 := by decide
  have den : (∏ p ∈ K, p) = 144786913369 := by decide
  rw [num, den] at bal
  change (2^a+1)*8192*(∏ p ∈ P \ K, (p+1)) = 2^(a+1)*6561*(∏ p ∈ P \ K, p)
  nlinarith only [bal]


private theorem data {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (e11 : n.factorization 3=11)
    (odd : Odd (padicValNat 2 n)) :
    let m := padicValNat 2 n
    let P := (n.primeFactors.erase 2).filter (fun p => p∉({3}:Finset ℕ))
    let K : Finset ℕ := {7,17,67,83,331,661}
    let Q := P \ K
    (∀ p∈Q,p.Prime ∧ p≠2) ∧ 3∉Q ∧
    (2^m+1)*8192*(∏ p∈Q,(p+1))=2^(m+1)*3^8*(∏ p∈Q,p) ∧
    3^(1+padicValNat 3 m)∣2^m+1 := by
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
  rw [e11] at E
  let m := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({3}:Finset ℕ))
  let K : Finset ℕ := {7,17,67,83,331,661}
  let Q := P \ K
  have bal : (2^m+1)*8192*(∏ p∈Q,(p+1))=2^(m+1)*3^8*(∏ p∈Q,p) := remove_fixed hP E
  have pQ : ∀ p∈Q,p.Prime ∧ p≠2 := fun p hp => hP p (mem_sdiff.mp hp).1
  have no3 : 3∉Q := by simp [Q,P,K]
  have hit : 3∣2+1 := by decide
  have seedval := padicValNat.pow_add_pow (by decide : Odd 3) (x:=2) (y:=1) hit (by decide) odd
  have eqv : padicValNat 3 (2^m+1)=1+padicValNat 3 m := by simpa [padicValNat.self] using seedval
  have seedpow : 3^(1+padicValNat 3 m)∣2^m+1 :=
    (padicValNat_dvd_iff_le (by positivity)).mpr eqv.ge
  exact ⟨pQ,no3,bal,seedpow⟩

theorem refined {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (e11 : n.factorization 3=11)
    (odd : Odd (padicValNat 2 n)) :
    2^(padicValNat 2 n).primeFactors.card + padicValNat 3 (padicValNat 2 n) ≤ 9 := by
  classical
  let m := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({3}:Finset ℕ))
  let K : Finset ℕ := {7,17,67,83,331,661}
  let Q := P \ K
  let R := (2^m+1).primeFactors.filter (fun q => q≠3 ∧ q%8=3)
  obtain ⟨pQ,no3,bal,seedpow⟩ := data h only e11 odd
  have cap : R.card+(1+padicValNat 3 m)≤8 := by
    apply RefinedBudget.capacity pQ no3 bal seedpow
    intro q hq
    obtain ⟨pf,q3,mod⟩ := mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors pf,q3,mod,Nat.dvd_of_mem_primeFactors pf⟩
  have count := count_exact h only odd (8-padicValNat 3 m) (show R.card+1≤8-padicValNat 3 m by omega)
  change 2^m.primeFactors.card ≤ (8-padicValNat 3 m)+(if 3∣m then 1 else 0) at count
  have flag : (if 3∣m then 1 else 0) ≤ 1 := by split <;> decide
  change 2^m.primeFactors.card+padicValNat 3 m≤9
  omega


theorem nine_obstruction {n x : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (e11 : n.factorization 3=11)
    (odd : Odd (padicValNat 2 n)) (xp : x.Prime) (xn : x∣n) (x17 : x≠17) (nine : 9∣x+1) :
    (padicValNat 2 n).primeFactors.card≤2 := by
  classical
  let m := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({3}:Finset ℕ))
  let K : Finset ℕ := {7,17,67,83,331,661}
  let Q := P \ K
  let R := (2^m+1).primeFactors.filter (fun q => q≠3 ∧ q%8=3)
  obtain ⟨pQ,no3,bal,seedpow⟩ := data h only e11 odd
  have hn := h.2.ne'
  have xQ : x∈Q := by
    have x2 : x≠2 := by omega
    have x3 : x≠3 := by omega
    have xP : x∈P := mem_filter.mpr ⟨mem_erase.mpr ⟨x2,
      Nat.mem_primeFactors.mpr ⟨xp,xn,hn⟩⟩,by simpa using x3⟩
    apply mem_sdiff.mpr
    refine ⟨xP,?_⟩
    simp only [K,mem_insert,mem_singleton]
    omega
  have cap : R.card+1+(1+padicValNat 3 m)≤8 := by
    apply RefinedBudget.capacity_nine pQ no3 bal seedpow xQ nine
    intro q hq
    obtain ⟨pf,q3,mod⟩ := mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors pf,q3,mod,Nat.dvd_of_mem_primeFactors pf⟩
  have count := count_exact h only odd (7-padicValNat 3 m) (show R.card+1≤7-padicValNat 3 m by omega)
  change 2^m.primeFactors.card ≤ 7-padicValNat 3 m+(if 3∣m then 1 else 0) at count
  have less : 2^m.primeFactors.card≤7 := by
    by_cases dv : 3∣m
    · rw [if_pos dv] at count
      have nz : m≠0 := by intro z; change Odd m at odd; rw [z] at odd; simp at odd
      have lower : 1≤padicValNat 3 m := (padicValNat_dvd_iff_le nz).mp (by simpa using dv)
      omega
    · rw [if_neg dv] at count
      omega
  change m.primeFactors.card≤2
  by_contra! bad
  have pl := Nat.pow_le_pow_right (by decide : 0<2) (show 3 ≤ m.primeFactors.card by omega)
  omega


#print axioms refined
#print axioms nine_obstruction
end ElevenSpecial
