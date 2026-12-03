import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1
import Mathlib
import Mathlib.NumberTheory.Multiplicity

-- Credit: @witeg4

namespace PowerfulPowersSelection

/-- A number 3 modulo 4 has a prime 3 modulo 4 to odd multiplicity. -/
theorem odd_factor {m : ℕ} (hm : m%4=3) :
    ∃ q ∈ m.primeFactors, q%4=3 ∧ Odd (padicValNat q m) := by
  have hn : m ≠ 0 := by omega
  by_contra! h
  have all_one (q : ℕ) (hq : q ∈ m.primeFactors) :
      (q : ZMod 4)^m.factorization q = 1 := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hodd : ¬2 ∣ q := fun H => (show ¬2 ∣ m by omega) (dvd_trans H hd)
    have val := (ZMod.natCast_mod q 4)
    rcases (show q%4=1 ∨ q%4=3 by omega) with H|H
    · have hq1 : (q : ZMod 4)=1 := by simpa [H] using val.symm
      simp [hq1]
    · have hq3 : (q : ZMod 4) = -1 := by rw [← val,H]; decide
      have he : Even (m.factorization q) := by
        rw [Nat.factorization_def _ hp]; exact Nat.not_odd_iff_even.mp (h q hq H)
      rw [hq3,he.neg_one_pow]
  have fact := Nat.prod_factorization_pow_eq_self hn
  rw [Nat.prod_factorization_eq_prod_primeFactors] at fact
  have hc := congrArg (fun z : ℕ => (z : ZMod 4)) fact
  simp only [Nat.cast_prod,Nat.cast_pow] at hc
  rw [Finset.prod_eq_one all_one] at hc
  have hm3 : (m : ZMod 4)=3 := by rw [← ZMod.natCast_mod m 4,hm]; decide
  rw [hm3] at hc; exact (by decide : (1 : ZMod 4) ≠ 3) hc

/-- The factor 3 has multiplicity one at every prime exponent p ≥ 5. -/
theorem three_val {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : padicValNat 3 (2^p+1)=1 := by
  have h3 : ¬3 ∣ p := by
    intro H; rcases (Nat.dvd_prime hp).mp H with H|H <;> omega
  have odd := hp.odd_of_ne_two (by omega)
  simpa [padicValNat.eq_zero_of_not_dvd h3] using
    (padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide) (by decide) (by decide) odd)

/-- Select a primitive larger prime of odd valuation from the prime-exponent factor. -/
theorem select_factor {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q%8=3 ∧ p < q ∧ p ∣ q-1 ∧ q ∣ 2^p+1 ∧ Odd (padicValNat q (2^p+1)) := by
  let m := (2^p+1)/3
  have op := hp.odd_of_ne_two (by omega)
  have hdiv : 3 ∣ 2^p+1 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast
    rw [show (2 : ZMod 3) = -1 by decide, op.neg_one_pow]; decide
  have split : 3*m=2^p+1 := Nat.mul_div_cancel' hdiv
  have mpos : m ≠ 0 := by intro H; simp [H] at split
  have h4 : 4 ∣ 2^p := by exact (show 2^2 ∣ 2^p from pow_dvd_pow 2 (by omega))
  have hm : m%4=3 := by omega
  obtain ⟨q,hq,q4,odd⟩ := odd_factor hm
  have qp := Nat.prime_of_mem_primeFactors hq
  have qm := Nat.dvd_of_mem_primeFactors hq
  have qdvd : q ∣ 2^p+1 := split ▸ dvd_mul_of_dvd_right qm 3
  have q3 : q ≠ 3 := by
    intro H; subst q
    have h9 : 3^2 ∣ 2^p+1 := by rw [←split]; exact Nat.mul_dvd_mul_left 3 qm
    have t := (Nat.pow_dvd_iff_le_padicValNat (by decide : 3 ≠ 1) (Nat.succ_ne_zero (2^p))).mp h9
    rw [three_val hp h5] at t; omega
  let : Fact q.Prime := ⟨qp⟩
  let : Fact p.Prime := ⟨hp⟩
  have hqnot3 : ¬q ∣ 3 := by intro H; rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp H with H|H <;> omega
  have val : padicValNat q (2^p+1)=padicValNat q m := by
    rw [←split, padicValNat.mul (by decide) mpos, padicValNat.eq_zero_of_not_dvd hqnot3,zero_add]
  have hzero := (ZMod.natCast_eq_zero_iff ..).mpr qdvd
  push_cast at hzero
  have neg_pow : (-2 : ZMod q)^p=1 := by rw [op.neg_pow]; linear_combination -hzero
  have ne_one : (-2 : ZMod q) ≠ 1 := by
    intro H; apply hqnot3; apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast; linear_combination -H
  have ne_zero : (-2 : ZMod q) ≠ 0 := by
    intro H; rw [H,zero_pow hp.ne_zero] at neg_pow; exact zero_ne_one neg_pow
  have ord : orderOf (-2 : ZMod q)=p := orderOf_eq_prime neg_pow ne_one
  have pd := ZMod.orderOf_dvd_card_sub_one ne_zero
  rw [ord] at pd
  have square : IsSquare (-2 : ZMod q) := by
    obtain ⟨k,hk⟩ := op
    refine ⟨(-2 : ZMod q)^(k+1),?_⟩
    rw [←pow_add, show k+1+(k+1)=p+1 by omega, pow_succ, neg_pow, one_mul]
  have q8 := (ZMod.exists_sq_eq_neg_two_iff (by omega : q ≠ 2)).mp square
  exact ⟨q,qp,by omega,by have := Nat.le_of_dvd (show 0<q-1 by have := qp.two_le; omega) pd; omega,pd,qdvd,val ▸ odd⟩

end PowerfulPowersSelection

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1.H1 := by
  intro p hp h5
  exact PowerfulPowersSelection.select_factor hp h5
