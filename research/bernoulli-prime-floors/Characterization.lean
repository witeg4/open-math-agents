import Mathlib

namespace BernoulliBranch

/-- Above the trial bound, no choice of preliminary divisor cutoff changes which
primes are counterexamples to a conditional compositeness assertion. -/
theorem screened_iff {a d L : ℕ} (hd : 0<d) (hL : 1≤L) (big : 2<a/d) (cutoff : L<a/d) (test : Prop) :
    ((∀ k : ℕ, 2≤k → k≤L → d≤a%(d*k)) → test →
      ∃ k, L<k ∧ k<a/d ∧ a%(d*k)<d) ↔ ¬((a/d).Prime ∧ test) := by
  let N := a/d
  have divtest (k : ℕ) : k ∣ N ↔ a%(d*k)<d := by
    change k ∣ a/d ↔ _
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mul_right_div_self]
    exact Nat.div_eq_zero_iff_lt hd
  constructor
  · intro step ⟨hp,ht⟩
    have clean (k : ℕ) (hk : 2≤k) (hu : k≤L) : d≤a%(d*k) := by
      by_contra! h
      rcases (Nat.dvd_prime hp).mp ((divtest k).mpr h) with h|h <;> omega
    obtain ⟨k,above,proper,hit⟩ := step clean ht
    rcases (Nat.dvd_prime hp).mp ((divtest k).mpr hit) with h|h <;> omega
  · intro noPrime clean ht
    have composite : ¬N.Prime := fun hp => noPrime ⟨hp,ht⟩
    have proper := (Nat.not_prime_iff_minFac_lt (show 2≤N by exact big.le)).mp composite
    have lower := (Nat.minFac_prime (by change a/d≠1; omega : N≠1)).two_le
    have hit := (divtest N.minFac).mp (Nat.minFac_dvd N)
    exact ⟨N.minFac,by by_contra! h; exact (clean _ lower h).not_gt hit,proper,hit⟩

theorem residue_criterion {N : ℕ} (hp : N.Prime) (large : 2<N) :
    (2 : ZMod N)^((N-1)/2)=1 ↔ N%8=1 ∨ N%8=7 := by
  letI : Fact N.Prime := ⟨hp⟩
  letI : Fact (2<N) := ⟨large⟩
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h := legendreSym.eq_pow N (2 : ℤ)
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
      show N/2=(N-1)/2 by omega] at h
  by_cases r : N%8=1 ∨ N%8=7
  · have eq : (2 : ZMod N)^((N-1)/2)=1 := by simpa [r,odd] using h.symm
    simp [r,eq]
  · have eq : (2 : ZMod N)^((N-1)/2) = -1 := by simpa [r,odd] using h.symm
    simp [eq,r,ZMod.neg_one_ne_one]

/-- The assigned half-power test is equivalent to excluding prime floors in two classes. -/
theorem positive_branch_iff {a d L : ℕ} (hd : 0<d) (hL : 1≤L) (big : 2<a/d) (cutoff : L<a/d) :
    ((∀ k : ℕ, 2≤k → k≤L → d≤a%(d*k)) → (2 : ZMod (a/d))^((a/d-1)/2)=1 →
      ∃ k, L<k ∧ k<a/d ∧ a%(d*k)<d) ↔ ¬((a/d).Prime ∧ ((a/d)%8=1 ∨ (a/d)%8=7)) := by
  rw [screened_iff hd hL big cutoff]
  apply not_congr
  exact and_congr_right (fun hp => residue_criterion hp big)

#print axioms positive_branch_iff
end BernoulliBranch
