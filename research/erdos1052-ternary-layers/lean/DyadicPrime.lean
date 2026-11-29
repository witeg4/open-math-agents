import Hit

namespace TernaryPrimitiveLayer

/-- Elementary primality certificate for a small divisor of a generalized
Fermat number. Every prime factor of a candidate has order 2^(k+1). -/
theorem prime_of_dyadic_hit {q k : ℕ} (qbig : 3<q) (qodd : ¬2∣q)
    (hit : q∣3^(2^k)+1) (small : q<(2*2^k+1)^2) : q.Prime := by
  by_contra bad
  let s := q.minFac
  have sp : s.Prime := Nat.minFac_prime (by omega)
  have sd : s∣q := Nat.minFac_dvd q
  have sh := sd.trans hit
  have s2 : s≠2 := by rintro h; exact qodd (h ▸ sd)
  have s3 : s≠3 := by
    intro h
    have hd : 3∣3^(2^k)+1 := h ▸ sh
    have base : 3∣3^(2^k) := dvd_pow_self 3 (by positivity)
    exact (by decide : ¬3∣1) ((Nat.dvd_add_iff_right base).mpr hd)
  have s5 : 5≤s := by
    have := sp.two_le
    by_contra! h
    have s4 : s=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (s4 ▸ sp)
  obtain ⟨j,hj,ord,_,b,hb⟩ := first_hit s5 (show 0<2^k by positivity) sh
  have dv : 2*b+1∣2^k := hb ▸ dvd_mul_left _ _
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  have oddOne : 2*b+1=1 := by
    cases v with
    | zero => simpa using hv
    | succ v => rw [pow_succ] at hv; omega
  rw [oddOne,mul_one] at hb
  let : Fact s.Prime := ⟨sp⟩
  have three : (3:ZMod s)≠0 := by
    intro z
    exact s3 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 s).mp (by simpa using z)))
  have orderDvd := ZMod.orderOf_dvd_card_sub_one three
  rw [ord,←hb] at orderDvd
  have hle := Nat.le_of_dvd (show 0<s-1 by omega) orderDvd
  have big := Nat.pow_le_pow_left (show 2*2^k+1≤s by omega) 2
  have upper : s^2≤q := Nat.minFac_sq_le_self (by omega) bad
  omega

def squarings (q : ℕ) : ℕ → ℕ
  | 0 => 3%q
  | k+1 => let a:=squarings q k; a*a%q

theorem squarings_eq (q k : ℕ) : squarings q k=3^(2^k)%q := by
  induction k with
  | zero => simp [squarings]
  | succ k ih => rw [squarings,ih,←Nat.mul_mod,pow_succ 2,pow_mul,pow_two]

theorem dyadic_hit_of_check {q k : ℕ} (h : (squarings q k+1)%q=0) : q∣3^(2^k)+1 := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,←squarings_eq]
  simpa only [Nat.add_mod_mod] using h

end TernaryPrimitiveLayer
