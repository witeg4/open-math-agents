import Mathlib

namespace BernoulliFloor

theorem remainder_test {a d k : ℕ} (hd : 0 < d) :
    a % (d*k) < d ↔ k ∣ a/d := by
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mul_right_div_self]
  exact (Nat.div_eq_zero_iff_lt hd).symm

/-- The +1 half-power branch is settled for all candidates 3 or 5 modulo eight. -/
theorem witness_of_residue {a d limit : ℕ} (hd : 0 < d)
    (sieve : ∀ k : ℕ, 2 ≤ k → k ≤ limit → d ≤ a % (d*k))
    (res : (a/d)%8=3 ∨ (a/d)%8=5)
    (euler : (2 : ZMod (a/d))^((a/d-1)/2)=1) :
    ∃ k, limit<k ∧ k<a/d ∧ a%(d*k)<d := by
  let N := a/d
  change N%8=3 ∨ N%8=5 at res
  change (2 : ZMod N)^((N-1)/2)=1 at euler
  have large : 2<N := by
    have rem := Nat.mod_le N 8
    omega
  have composite : ¬ N.Prime := by
    intro prime
    haveI : Fact N.Prime := ⟨prime⟩
    haveI : Fact (2<N) := ⟨large⟩
    have leg : legendreSym N 2 = -1 := by
      rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
      split_ifs <;> omega
    have pow := legendreSym.eq_pow N (2 : ℤ)
    rw [leg, show N/2=(N-1)/2 by omega] at pow
    have contra : (-1 : ZMod N) = 1 := by simpa using pow.trans (by simpa using euler)
    exact ZMod.neg_one_ne_one contra
  have factor := Nat.minFac_dvd N
  have small := (Nat.not_prime_iff_minFac_lt (by omega : 2≤N)).mp composite
  have two := (Nat.minFac_prime (by omega : N≠1)).two_le
  have hit := (remainder_test (a:=a) (k:=N.minFac) hd).mpr factor
  exact ⟨N.minFac,by by_contra! h; exact (sieve _ two h).not_gt hit,small,hit⟩

#print axioms witness_of_residue
end BernoulliFloor
