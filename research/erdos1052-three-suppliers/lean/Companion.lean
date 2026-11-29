import ThreeExact

namespace MultiSupplier
open Finset

theorem prime_two_mod_three (m : ℕ) (r : m%3=2) : ∃ p : ℕ,p.Prime ∧ p∣m ∧ p%3=2 := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl p,r⟩
  | mul a b ia ib =>
    rw [Nat.mul_mod] at r
    have cases : a%3=2 ∨ b%3=2 := by
      by_contra! neither
      have ac : a%3=0 ∨ a%3=1 := by omega
      have bc : b%3=0 ∨ b%3=1 := by omega
      rcases ac with ha|ha <;> rcases bc with hb|hb <;> rw [ha,hb] at r <;> omega
    obtain ha|hb := cases
    · obtain ⟨p,pr,div,res⟩ := ia ha
      exact ⟨p,pr,div.trans (dvd_mul_right a b),res⟩
    · obtain ⟨p,pr,div,res⟩ := ib hb
      exact ⟨p,pr,div.trans (dvd_mul_left b a),res⟩

theorem companion {n q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (qm : q∈n.primeFactors) (big : 5≤q) (res : q%3=2) (cube : n.factorization q=3)
    (limited : n.factorization 3≤2) (binary : 2∈n.primeFactors) (no : ¬q∣comp n 2) :
    Even (n.factorization 2) ∧ ∃ z∈n.primeFactors, z≠2 ∧ z≠q ∧ z%3=2 ∧
      Even (n.factorization z) ∧ 2≤n.factorization z ∧ z∣comp n 2 := by
  have row : 2≤(comp n q).factorization 3 := by
    change 2≤(1+q^n.factorization q).factorization 3
    rw [cube,three_row res (by decide : Odd 3)]
    have first := Nat.prime_three.factorization_pos_of_dvd (show q+1≠0 by omega)
      (show 3∣q+1 by omega)
    rw [Nat.prime_three.factorization_self]
    omega
  have square := (Nat.prime_three.pow_dvd_iff_le_factorization (by simp [comp])).mpr row
  have qsrc : q∈sources n 3 := mem_filter.mpr ⟨qm,(dvd_pow_self 3 (by decide : 2≠0)).trans square⟩
  have lim := extra_if_square unit Nat.prime_three (by decide) qsrc square
  have sole : ∀ {x : ℕ},x∈sources n 3 → x=q := by
    intro x xm
    by_contra ne
    have two : ({x,q}:Finset ℕ)⊆sources n 3 := by simp [insert_subset_iff,xm,qsrc]
    have count := card_le_card two
    simp [ne] at count
    omega
  have evenOf {x : ℕ} (m : x∈n.primeFactors) (other : x≠q) (r : x%3=2) :
      Even (n.factorization x) := by
    rcases Nat.even_or_odd (n.factorization x) with h|h
    · exact h
    · exfalso
      apply other
      apply sole
      refine mem_filter.mpr ⟨m,?_⟩
      have dv : 3∣x+1 := by omega
      simpa only [comp,one_pow,Nat.add_comm 1 (x^n.factorization x)] using (Nat.dvd_trans dv (h.nat_add_dvd_pow_add_pow x 1))
  have even := evenOf binary (by omega) (by decide)
  refine ⟨even,?_⟩
  have base : comp n 2%3=2 := by
    obtain ⟨k,hk⟩ := even
    have ex : n.factorization 2=2*k := by omega
    have same : (4:ℕ)^k ≡ 1^k [MOD 3] := (show 4 ≡ 1 [MOD 3] by decide).pow k
    rw [one_pow] at same
    change 4^k%3=1%3 at same
    simp only [comp,ex,pow_mul]
    change (1+4^k)%3=2
    omega
  obtain ⟨z,zp,zd,zr⟩ := prime_two_mod_three _ base
  have nottwo : z≠2 := by
    rintro rfl
    have ea := Nat.prime_two.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors binary)
    have evenPow := dvd_pow_self 2 (by omega : n.factorization 2≠0)
    change 2∣1+2^n.factorization 2 at zd
    omega
  have notq : z≠q := fun eqn => no (eqn ▸ zd)
  obtain ⟨npos,prod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect unit
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod npos.ne'] at prod
  have all := zd.trans (dvd_prod_of_mem (comp n) binary)
  change z ∣ (∏ j∈n.primeFactors,(1+j^n.factorization j)) at all
  rw [prod] at all
  have dn : z∣n := (zp.dvd_mul.mp all).resolve_left (fun dv => nottwo ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp dv))
  have zm := Nat.mem_primeFactors.mpr ⟨zp,dn,npos.ne'⟩
  have ev := evenOf zm notq zr
  have ep := zp.factorization_pos_of_dvd npos.ne' dn
  exact ⟨z,zm,nottwo,notq,zr,ev,by obtain ⟨k,h⟩ := ev; omega,zd⟩
#print axioms companion
end MultiSupplier
