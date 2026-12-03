import Mathlib

/-! Quadratic restrictions on the prime-power components of odd almost-perfect squares. -/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace OddAlmostPerfect

/-- Two is a square modulo each prime divisor of the divisor sum. -/
theorem prime_sigma {n q : ℕ} (sq : IsSquare n) (eqn : 1 + σ 1 n = 2*n)
    (hq : q.Prime) (hd : q ∣ σ 1 n) : q%8=1 ∨ q%8=7 := by
  obtain ⟨s,hs⟩ := sq
  have q2 : q ≠ 2 := by intro h; subst q; omega
  let : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_two_iff q2).mp
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr hd
  rw [hs] at eqn hz
  have he := congrArg (fun x : ℕ => (x : ZMod q)) eqn
  push_cast at he
  rw [hz,add_zero] at he
  refine ⟨2*(s : ZMod q),?_⟩
  linear_combination 2 * he

/-- Products of primes congruent to ±1 remain in the same two residue classes. -/
theorem divisor_sigma {n d : ℕ} (sq : IsSquare n) (eqn : 1 + σ 1 n = 2*n)
    (hd : d ∣ σ 1 n) : d%8=1 ∨ d%8=7 := by
  induction d using induction_on_primes with
  | zero => simp at hd; omega
  | one => decide
  | prime_mul p m hp ih =>
    have a := prime_sigma sq eqn hp (dvd_trans (dvd_mul_right p m) hd)
    have b := ih (dvd_trans (dvd_mul_left m p) hd)
    rw [Nat.mul_mod]
    rcases a with h|h <;> rcases b with g|g <;> simp [h,g]

/-- Group the geometric sum into blocks of three. -/
theorem phi3_dvd_sum (p b : ℕ) : p^2+p+1 ∣ ∑ i ∈ range (3*b), p^i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add]
    apply dvd_add ih
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_add, pow_zero,
      pow_one, mul_one]
    exact ⟨p^(3*b),by ring⟩

theorem phi3_dvd_sigma {p n : ℕ} (hp : p ∈ n.primeFactors)
    (he : 3 ∣ n.factorization p + 1) : p^2+p+1 ∣ σ 1 n := by
  have nz : n ≠ 0 := by intro h; subst n; simp at hp
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul nz]
  simp only [mul_one]
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hp)
  obtain ⟨b,hb⟩ := he
  rw [hb]
  exact phi3_dvd_sum p b

/-- Every component with exponent 2 modulo 3 has base 5 or 23 modulo 24. -/
theorem prime_mod24 {p n : ℕ} (sq : IsSquare n) (eqn : 1+σ 1 n=2*n) (odd : Odd n)
    (hp : p ∈ n.primeFactors) (he : 3 ∣ n.factorization p+1) : p%24=5 ∨ p%24=23 := by
  have hd := phi3_dvd_sigma hp he
  have good := divisor_sigma sq eqn hd
  have np2 : ¬2 ∣ p := fun h => (Nat.not_even_iff_odd.mpr odd)
    (even_iff_two_dvd.mpr (dvd_trans h (Nat.dvd_of_mem_primeFactors hp)))
  have np3 : ¬3 ∣ p^2+p+1 := fun h => by
    have := prime_sigma sq eqn (by decide : Nat.Prime 3) (dvd_trans h hd)
    omega
  have p3 : p ≠ 3 := by intro h; subst p; norm_num at good
  have prime := Nat.prime_of_mem_primeFactors hp
  have cop : ¬3 ∣ p := fun h => by
    rcases (Nat.dvd_prime prime).mp h with h|h <;> omega
  have residues (j : ℕ) : (p^2+p+1)%j = (((p%j)^2+p%j+1)%j) := by
    simp [Nat.add_mod, Nat.pow_mod]
  have r8 := residues 8
  have r3 := residues 3
  have np3' := Nat.dvd_iff_mod_eq_zero.not.mp np3
  have m8 : p%8=5 ∨ p%8=7 := by
    have hlt : p%8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases v : p%8 <;> simp at r8 <;> omega
  have m3 : p%3=2 := by
    have hlt : p%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases v : p%3 <;> simp at r3 <;> omega
  omega

/-- A square divisible by 3 needs another prime congruent to 1 modulo 3,
since every component based at 0 or −1 would otherwise contribute 1 to σ modulo 3. -/
theorem another_prime_of_three {n : ℕ} (sq : IsSquare n) (eqn : 1+σ 1 n=2*n) (hd : 3 ∣ n) :
    ∃ p ∈ n.primeFactors, p%3=1 := by
  by_contra! h
  have nz : n ≠ 0 := by intro H; subst n; simp at eqn
  have each (p : ℕ) (hp : p ∈ n.primeFactors) :
      ∑ i ∈ range (n.factorization p+1), (p : ZMod 3)^i = 1 := by
    have ne := h p hp
    have cases : p%3=0 ∨ p%3=2 := by omega
    rcases cases with hc|hc
    · have z : (p : ZMod 3)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_iff_mod_eq_zero.mpr hc)
      rw [z, geom_sum_succ']
      by_cases e : n.factorization p = 0 <;> simp [e]
    · have z : (p : ZMod 3) = -1 := by rw [← ZMod.natCast_mod p 3,hc]; decide
      have even : Even (n.factorization p) := by
        obtain ⟨s,hs⟩ := sq
        have sn : s ≠ 0 := by intro H; simp [H] at hs; contradiction
        rw [hs,Nat.factorization_mul sn sn]
        exact ⟨s.factorization p,rfl⟩
      rw [z,neg_one_geom_sum]
      simp [Nat.even_add_one,even]
  have sumone : ((σ 1 n : ℕ) : ZMod 3)=1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul nz]
    push_cast
    simp only [mul_one]
    exact Finset.prod_eq_one each
  have he := congrArg (fun x : ℕ => (x : ZMod 3)) eqn
  have z := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at he
  rw [sumone,z,mul_zero] at he
  exact (by decide : (1 : ZMod 3)+1 ≠ 0) he

/-- If 3 divides the square, at least two distinct prime exponents fail the
condition e = 2 modulo 3. -/
theorem two_exceptions_of_three {n : ℕ} (sq : IsSquare n) (eqn : 1+σ 1 n=2*n) (odd : Odd n)
    (hd : 3 ∣ n) : ¬3 ∣ n.factorization 3+1 ∧
    ∃ p ∈ n.primeFactors, p ≠ 3 ∧ ¬3 ∣ n.factorization p+1 := by
  have nz : n ≠ 0 := by intro h; subst n; simp at odd
  constructor
  · intro h
    have := prime_mod24 sq eqn odd ((by decide : Nat.Prime 3).mem_primeFactors hd nz) h
    omega
  · obtain ⟨p,hp,r⟩ := another_prime_of_three sq eqn hd
    refine ⟨p,hp,by omega,?_⟩
    intro he
    have := prime_mod24 sq eqn odd hp he
    omega

end OddAlmostPerfect
