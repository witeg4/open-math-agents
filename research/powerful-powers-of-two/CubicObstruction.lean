import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib
import Mathlib.NumberTheory.Multiplicity

namespace PowerfulPowers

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

/-- The extra square required for powerfulness forces a cube when the valuation is odd. -/
theorem cube_from_factor {n p q : ℕ} (hn : Odd n) (pd : p ∣ n) (qp : q.Prime)
    (q4 : q%4=3) (qdn : ¬q ∣ n) (qp1 : p ∣ q-1) (qd : q ∣ 2^p+1)
    (odd : Odd (padicValNat q (2^p+1))) (power : (2^n+1 : ℕ).Powerful) :
    q^3 ∣ 2^(q-1)-1 := by
  let : Fact q.Prime := ⟨qp⟩
  obtain ⟨s,rfl⟩ := pd
  obtain ⟨op,os⟩ := Nat.odd_mul.mp hn
  have oq : Odd q := Nat.odd_iff.mpr (by omega)
  have qds : ¬q ∣ s := fun H => qdn (dvd_mul_of_dvd_right H p)
  have base : ¬q ∣ 2^p := fun H => qp.not_dvd_one (by simpa using Nat.dvd_sub qd H)
  have val : padicValNat q (2^(p*s)+1)=padicValNat q (2^p+1) := by
    rw [pow_mul]; simpa [padicValNat.eq_zero_of_not_dvd qds] using
      padicValNat.pow_add_pow (p:=q) (x:=2^p) (y:=1) oq qd base os
  have pos := (Nat.pow_dvd_iff_le_padicValNat qp.ne_one (Nat.succ_ne_zero (2^p)) (k:=1)).mp (by simpa using qd)
  have qsum : q ∣ 2^(p*s)+1 := by
    simpa using (Nat.pow_dvd_iff_le_padicValNat qp.ne_one (Nat.succ_ne_zero (2^(p*s))) (k:=1)).mpr (val ▸ pos)
  have square := power q (qp.mem_primeFactors qsum (Nat.succ_ne_zero _))
  have low := (Nat.pow_dvd_iff_le_padicValNat qp.ne_one (Nat.succ_ne_zero (2^(p*s)))).mp square
  rw [val] at low
  obtain ⟨j,hj⟩ := odd
  have three : 3 ≤ padicValNat q (2^p+1) := by omega
  have cube : q^3 ∣ 2^p+1 := (Nat.pow_dvd_iff_le_padicValNat qp.ne_one (Nat.succ_ne_zero (2^p))).mpr three
  obtain ⟨u,hu⟩ := qp1
  have hzero := (ZMod.natCast_eq_zero_iff ..).mpr cube
  push_cast at hzero
  have neg : (-2 : ZMod (q^3))^p=1 := by rw [op.neg_pow]; linear_combination -hzero
  have ev : Even (q-1) := Nat.even_iff.mpr (by omega)
  have full : (2 : ZMod (q^3))^(q-1)=1 := by
    rw [← ev.neg_pow, hu, pow_mul,neg,one_pow]
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,full,sub_self]

/-- The maximal prime divisor is bigger than three for any admissible exponent above 3. -/
theorem largest_prime {n : ℕ} (size : 3 < n) (hn : Odd n) (h3 : 3 ∣ n) (h9 : 9 ∣ n → 19 ∣ n) :
    ∃ p ∈ n.primeFactors, 5 ≤ p ∧ ∀ q ∈ n.primeFactors, q ≤ p := by
  obtain ⟨m,hm⟩ := h3
  have m1 : m ≠ 1 := by omega
  let r := m.minFac
  have rp : r.Prime := Nat.minFac_prime m1
  have rd : r ∣ m := Nat.minFac_dvd m
  have rn : r ∣ n := hm ▸ dvd_mul_of_dvd_right rd 3
  have good : ∃ t ∈ n.primeFactors, 5 ≤ t := by
    by_cases h : r=3
    · have h99 : 9 ∣ n := by rw [hm]; exact Nat.mul_dvd_mul_left 3 (h ▸ rd)
      exact ⟨19,(by decide : Nat.Prime 19).mem_primeFactors (h9 h99) (by omega),by decide⟩
    · have nr2 : r ≠ 2 := fun e => (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (e ▸ rn))
      have nr4 : r ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ rp)
      exact ⟨r,rp.mem_primeFactors rn (by omega),by have := rp.two_le; omega⟩
  obtain ⟨t,ht,ht5⟩ := good
  have nonempty : n.primeFactors.Nonempty := ⟨t,ht⟩
  exact ⟨_,Finset.max'_mem _ nonempty, ht5.trans (Finset.le_max' _ _ ht),fun _ h => Finset.le_max' _ _ h⟩

/-- A seed factor of multiplicity one remains an obstruction at every odd multiple
of the seed exponent whose quotient is coprime to this factor (the parent reduction’s LTE argument). -/
theorem simple_seed {n d t : ℕ} (hn : Odd n) (dd : d ∣ n) (ht : t.Prime) (ot : Odd t)
    (td : t ∣ 2^d+1) (ts : ¬t^2 ∣ 2^d+1) (tn : ¬t ∣ n) : ¬(2^n+1 : ℕ).Powerful := by
  let : Fact t.Prime := ⟨ht⟩
  obtain ⟨s,rfl⟩ := dd
  have os := (Nat.odd_mul.mp hn).2
  have nt : ¬t ∣ s := fun H => tn (dvd_mul_of_dvd_right H d)
  have nx : ¬t ∣ 2^d := fun H => ht.not_dvd_one (by simpa using Nat.dvd_sub td H)
  have val : padicValNat t (2^(d*s)+1)=padicValNat t (2^d+1) := by
    rw [pow_mul]; simpa [padicValNat.eq_zero_of_not_dvd nt] using
      padicValNat.pow_add_pow (p:=t) (x:=2^d) (y:=1) ot td nx os
  have transfer (e : ℕ) : t^e ∣ 2^(d*s)+1 ↔ t^e ∣ 2^d+1 := by
    rw [Nat.pow_dvd_iff_le_padicValNat ht.ne_one (Nat.succ_ne_zero _),
      Nat.pow_dvd_iff_le_padicValNat ht.ne_one (Nat.succ_ne_zero _), val]
  have factor : t ∣ 2^(d*s)+1 := by simpa using (transfer 1).mpr (by simpa using td)
  exact fun power => ts ((transfer 2).mp (power t (ht.mem_primeFactors factor (Nat.succ_ne_zero _))))

/-- Any eligible powerful example beyond n=3 supplies a base-two cubic Wieferich
prime congruent to 3 modulo 8, paired with the greatest prime divisor of n. -/
theorem exceptional_pair {n : ℕ} (size : 3<n) (hn : Odd n) (hd : 3 ∣ n)
    (h9 : 9 ∣ n → 19 ∣ n) (power : (2^n+1 : ℕ).Powerful) :
    ∃ p ∈ n.primeFactors, (∀ t ∈ n.primeFactors, t≤p) ∧ ∃ q : ℕ, q.Prime ∧ q%8=3 ∧
      p<q ∧ p ∣ q-1 ∧ q ∣ 2^p+1 ∧ q^3 ∣ 2^(q-1)-1 := by
  obtain ⟨p,hp,p5,maximal⟩ := largest_prime size hn hd h9
  obtain ⟨q,hq,q8,pq,pd,qd,odd⟩ := select_factor (Nat.prime_of_mem_primeFactors hp) p5
  have qn : ¬q ∣ n := fun H => pq.not_ge (maximal q (hq.mem_primeFactors H (by omega)))
  exact ⟨p,hp,maximal,q,hq,q8,pq,pd,qd,cube_from_factor hn (Nat.dvd_of_mem_primeFactors hp) hq
    (by omega) qn pd qd odd power⟩

end PowerfulPowers
