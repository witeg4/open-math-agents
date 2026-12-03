import OMAReductions.R_mo_461219_R1_H1_R1

/-! The even divisor-sum conjecture at twice every odd prime. -/
namespace DivisorCriterion
open Finset Nat
open scoped ArithmeticFunction

private theorem factor_of_sigma {p N : ℕ} (hp : p.Prime) (hn : N ≠ 0)
    (divides : p ∣ ∑ d ∈ N.divisors, d) :
    ∃ q e t : ℕ, q.Prime ∧ 0 < e ∧ q^e*t=N ∧ ¬q∣t ∧
      p ∣ ∑ j ∈ range (e+1), q^j := by
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn] at divides
  simp only [mul_one] at divides
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp divides
  have pq := Nat.prime_of_mem_primeFactors hq
  exact ⟨q,N.factorization q,ordCompl[q] N,pq,
    pq.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq),
    Nat.ordProj_mul_ordCompl_eq_self N q,Nat.not_dvd_ordCompl pq hn,hdiv⟩

private theorem geom_bound {q : ℕ} (hq : 2 ≤ q) (e : ℕ) :
    ∑ j ∈ range (e+1), q^j < 2*q^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_left (q^e) hq]

theorem prime_sigma {p N k : ℕ} (hp : p.Prime) (big : 8*k+4 ≤ p)
    (shape : N+1=2*k*p ∨ N=2*k*p+1) (divides : p ∣ ∑ d ∈ N.divisors, d) (hn : N ≠ 0) :
    N.Prime ∧ N+1=2*k*p := by
  obtain ⟨q,e,t,hq,he,prod,exactPower,hit⟩ := factor_of_sigma hp hn divides
  have tpos : 0<t := Nat.pos_of_ne_zero (fun h => hn (by simpa [h] using prod.symm))
  have gpos : 0 < ∑ j ∈ range (e+1), q^j := by
    rw [sum_range_succ']; simp
  have pbound := (Nat.le_of_dvd gpos hit).trans_lt (geom_bound hq.two_le e)
  have tsmall : 2*t<p := by
    have mul := Nat.mul_lt_mul_of_pos_right pbound tpos
    have cap : p*t < 4*k*p+3 := by
      rcases shape with h|h <;> nlinarith only [mul,prod,h]
    by_contra hb
    have tk : 4*k+2 ≤ t := by omega
    nlinarith [Nat.mul_le_mul_left p tk]
  have sum0 : (∑ j ∈ range (e+1), (q:ZMod p)^j) = 0 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at z; exact z
  have geom := geom_sum_mul (q:ZMod p) (e+1)
  rw [sum0,zero_mul] at geom
  have power : (q:ZMod p)^(e+1)=1 := by linear_combination -geom
  have relation : (q:ZMod p)*(N:ZMod p)=(t:ZMod p) := by
    rw [←prod]; push_cast
    calc _ = (q:ZMod p)^(e+1)*t := by ring
         _ = _ := by rw [power,one_mul]
  have minus (hs : N+1=2*k*p) : (q:ZMod p) + t = 0 := by
    have hcast := congrArg (fun x : ℕ => (x:ZMod p)) hs
    push_cast at hcast
    simp only [ZMod.natCast_self,mul_zero] at hcast
    linear_combination (q:ZMod p)*hcast - relation
  have plus (hs : N=2*k*p+1) : (q:ZMod p)=(t:ZMod p) := by
    rw [hs] at relation
    push_cast at relation
    simpa only [ZMod.natCast_self,mul_zero,zero_add,mul_one] using relation
  by_cases one : e=1
  · subst e
    simp [sum_range_succ] at sum0
    rw [pow_one] at prod
    rcases shape with h|h
    · have hcast : (t:ZMod p)=1 := by linear_combination minus h - sum0
      rw [← Nat.cast_one (R := ZMod p)] at hcast
      have v := congrArg ZMod.val hcast
      have hp1 : 1<p := by omega
      change (t:ZMod p).val = ((1:ℕ):ZMod p).val at v
      rw [ZMod.val_natCast_of_lt (by omega : t<p),ZMod.val_natCast_of_lt hp1] at v
      rw [v,mul_one] at prod
      exact ⟨prod ▸ hq,h⟩
    · have z : ((t+1:ℕ):ZMod p)=0 := by push_cast; linear_combination sum0 - plus h
      have dv := (ZMod.natCast_eq_zero_iff _ _).mp z
      have := Nat.le_of_dvd (by omega : 0<t+1) dv; omega
  · have e2 : 2≤e := by omega
    have sqle : q^2 ≤ q^e := Nat.pow_le_pow_right (by have := hq.two_le; omega) e2
    have qs : q^2 ≤ N := by nlinarith [Nat.mul_le_mul_left (q^e) tpos]
    have qsmall : 2*q<p := by
      by_contra hh
      have sq := Nat.mul_le_mul (show p≤2*q by omega) (show p≤2*q by omega)
      have lower := Nat.mul_le_mul_left p big
      rcases shape with h|h <;> nlinarith only [qs,sq,lower,h,big]
    rcases shape with h|h
    · have z : ((q+t:ℕ):ZMod p)=0 := by push_cast; exact minus h
      have dv := (ZMod.natCast_eq_zero_iff _ _).mp z
      have := Nat.le_of_dvd (by omega : 0<q+t) dv; omega
    · have v := congrArg ZMod.val (plus h)
      rw [ZMod.val_natCast_of_lt (by omega : q<p),ZMod.val_natCast_of_lt (by omega : t<p)] at v
      exact False.elim (exactPower (by rw [v]))

end DivisorCriterion

theorem OMA.solution : OMA.R_mo_461219_R1_H1_R1.H1 := fun _ _ _ => DivisorCriterion.prime_sigma
