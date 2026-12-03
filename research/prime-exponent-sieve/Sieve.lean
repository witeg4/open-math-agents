import Mathlib

namespace TwinExponents

def survivors : List ℕ := [4,6,12,16,18,22,24,28,34,36,42,46,48,52,54,58]

private theorem periodic (p k : ℕ) (h : 3^60 ≡ 1 [MOD p]) :
    32*3^k ≡ 32*3^(k%60) [MOD p] := by
  apply Nat.ModEq.mul_left
  calc
    3^k = 3^(k%60) * (3^60)^(k/60) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 3^(k%60) * 1^(k/60) [MOD p] := (h.pow _).mul_left _
    _ = _ := by simp

private theorem table : ∀ r : Fin 60,
    (32*3^r.val)%5 ≠ 1 → (32*3^r.val)%5 ≠ 4 →
    (32*3^r.val)%7 ≠ 1 → (32*3^r.val)%7 ≠ 6 →
    (32*3^r.val)%11 ≠ 1 → (32*3^r.val)%11 ≠ 10 → r.val ∈ survivors := by decide

set_option maxHeartbeats 3000000 in
theorem sieve (k : ℕ) (hm : Nat.Prime (32*3^k-1)) (hp : Nat.Prime (32*3^k+1)) :
    k % 60 ∈ survivors := by
  have large : 0 < 3^k := by positivity
  have excl (p : ℕ) (lo : 1<p) (hi : p<30) :
      ¬p ∣ 32*3^k-1 ∧ ¬p ∣ 32*3^k+1 := by
    constructor
    · intro d
      have := hm.eq_one_or_self_of_dvd p d
      omega
    · intro d
      have := hp.eq_one_or_self_of_dvd p d
      omega
  have e5 := excl 5 (by decide) (by decide)
  have e7 := excl 7 (by decide) (by decide)
  have e11 := excl 11 (by decide) (by decide)
  have h5 := periodic 5 k (by decide)
  have h7 := periodic 7 k (by decide)
  have h11 := periodic 11 k (by decide)
  unfold Nat.ModEq at h5 h7 h11
  apply table ⟨k%60, Nat.mod_lt _ (by decide)⟩
  all_goals dsimp only
  · rw [← h5]; clear e7 e11 h7 h11; omega
  · rw [← h5]; clear e7 e11 h7 h11; omega
  · rw [← h7]; clear e5 e11 h5 h11; omega
  · rw [← h7]; clear e5 e11 h5 h11; omega
  · rw [← h11]; clear e5 e7 h5 h7; omega
  · rw [← h11]; clear e5 e7 h5 h7; omega

theorem intersection_at_four : Nat.Prime (32*3^4-1) ∧ Nat.Prime (32*3^4+1) := by
  norm_num


/-- For every surviving class, the first two lower neighbors are coprime,
and the first two upper neighbors are also coprime. -/
private theorem two_samples : ∀ r : Fin 60, r.val ∈ survivors →
    Nat.gcd (32*3^r.val-1) (32*3^(r.val+60)-1) = 1 ∧
    Nat.gcd (32*3^r.val+1) (32*3^(r.val+60)+1) = 1 := by decide

/-- A common divisor fixed across an entire class, with the same choice of
neighbor throughout, must be one on every one of the sixteen classes. -/
theorem no_fixed_divisor (r : Fin 60) (hr : r.val ∈ survivors) (d : ℕ)
    (h : (∀ t : ℕ, d ∣ 32*3^(r.val+60*t)-1) ∨
         (∀ t : ℕ, d ∣ 32*3^(r.val+60*t)+1)) : d = 1 := by
  obtain ⟨hl,hu⟩ := two_samples r hr
  apply Nat.eq_one_of_dvd_one
  rcases h with low | high
  · rw [← hl]
    apply Nat.dvd_gcd
    · simpa using low 0
    · simpa using low 1
  · rw [← hu]
    apply Nat.dvd_gcd
    · simpa using high 0
    · simpa using high 1


def finalClasses : List ℕ := [4,12,16,24,28,36,48,52]

private theorem table41 : ∀ r : Fin 120, r.val % 60 ∈ survivors →
    (32*3^(r.val%8))%41 ≠ 1 → (32*3^(r.val%8))%41 ≠ 40 →
    r.val % 60 ∈ finalClasses := by decide

/-- The extra prime 41 can alternate between the two neighbors. -/
theorem eight_classes (k : ℕ) (hm : Nat.Prime (32*3^k-1)) (hp : Nat.Prime (32*3^k+1)) :
    k%60 ∈ finalClasses := by
  by_cases hk : k=0
  · subst k
    norm_num at hp
  have large : 3 ≤ 3^k := by
    calc
      3 = 3^1 := by decide
      _ ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
  have excl : ¬41 ∣ 32*3^k-1 ∧ ¬41 ∣ 32*3^k+1 := by
    constructor
    · intro d
      have := hm.eq_one_or_self_of_dvd 41 d
      omega
    · intro d
      have := hp.eq_one_or_self_of_dvd 41 d
      omega
  have phase : 32*3^k ≡ 32*3^(k%8) [MOD 41] := by
    apply Nat.ModEq.mul_left
    calc
      3^k = 3^(k%8) * (3^8)^(k/8) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 3^(k%8) * 1^(k/8) [MOD 41] :=
        ((show 3^8 ≡ 1 [MOD 41] by decide).pow _).mul_left _
      _ = _ := by simp
  have tab := table41 ⟨k%120, Nat.mod_lt _ (by decide)⟩
  dsimp only at tab
  rw [Nat.mod_mod_of_dvd k (by decide : 60 ∣ 120),
      Nat.mod_mod_of_dvd k (by decide : 8 ∣ 120)] at tab
  unfold Nat.ModEq at phase
  apply tab (sieve k hm hp) <;> rw [← phase] <;> omega

/-- No fixed prime can cover an entire surviving class, even if it is
allowed to switch between the two neighbors on different exponents. -/
theorem no_covering_prime (r : Fin 60) (hr : r.val ∈ finalClasses) (d : ℕ)
    (h : ∀ t : ℕ, d ∣ (32*3^(r.val+60*t))^2-1) : d = 1 := by
  have cert : ∀ s : Fin 60, s.val ∈ finalClasses →
      Nat.gcd ((32*3^s.val)^2-1) ((32*3^(s.val+60))^2-1) = 1 := by decide
  apply Nat.eq_one_of_dvd_one
  rw [← cert r hr]
  apply Nat.dvd_gcd
  · simpa using h 0
  · simpa using h 1

end TwinExponents
#print axioms TwinExponents.sieve
#print axioms TwinExponents.no_fixed_divisor
#print axioms TwinExponents.eight_classes
#print axioms TwinExponents.no_covering_prime
