import OddLargest
import Mathlib.Data.Nat.MaxPowDiv

namespace OddSeedCofactor
/-- The largest residue-two prime power in the binary exponent forces a
strictly larger prime in the remaining odd factor after the seed is removed. -/
theorem odd_remainder {n l k : ℕ} (hp : OddThreeBudget.Balanced n)
    (odd : Odd (padicValNat 2 n)) (one : n.factorization 3=1)
    (prime : l.Prime) (ol : Odd l) (rl : l%3=2)
    (div : l^(k+1) ∣ padicValNat 2 n)
    (maximal : ∀ q, q.Prime → q%3=2 → q∣padicValNat 2 n → q≤l) :
    ∃ q, q.Prime ∧ q%3=2 ∧ l^(k+1)<q ∧ orderOf (-2 : ZMod q)=l^(k+1) ∧
      q ∣ n / (2^(padicValNat 2 n) * (2^(padicValNat 2 n)+1)) := by
  let b:=2^(padicValNat 2 n)
  obtain ⟨q,qp,rq,lt,ord,rem⟩:=largest hp odd one prime ol rl div maximal
  refine ⟨q,qp,rq,lt,ord,?_⟩
  have bpos : 0<b := pow_pos (by decide) _
  have seed : b+1∣n := OddThreeBudget.seed_divides hp odd
  have binary : b∣n := pow_padicValNat_dvd
  have cop : Nat.Coprime b (b+1) := by simp
  have joint : b*(b+1)∣n := cop.mul_dvd_of_dvd_of_dvd binary seed
  obtain ⟨c,hc⟩:=joint
  have hit : q∣b*c := by
    change q∣n/(b+1) at rem
    rw [hc,show b*(b+1)*c=(b+1)*(b*c) by ring,Nat.mul_div_cancel_left _ (by omega)] at rem
    exact rem
  have q2 : q≠2 := by
    have lp : l≤l^(k+1) := by simpa using (Nat.pow_le_pow_right prime.pos (show 1≤k+1 by omega))
    have:=prime.two_le
    omega
  have nb : ¬q∣b := fun dv => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow dv))
  have endHit: q∣c := (qp.dvd_mul.mp hit).resolve_left nb
  change q∣n/(b*(b+1))
  rw [hc,Nat.mul_div_cancel_left _ (Nat.mul_pos bpos (by omega))]
  exact endHit
#print axioms odd_remainder
end OddSeedCofactor
