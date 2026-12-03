import OMAStatements.S_oeis_a298904

namespace PrimeFactorOrbits
open OMA.S_oeis_a298904

theorem upward {a b : ℕ} (ap : 0 < a) (h : Step a b) (ab : a < b) : b = 2*a-1 := by
  obtain ⟨m, hm⟩ := h.2
  have hb := h.1.two_le
  by_contra ne
  have hm2 : 2 ≤ m := by
    rcases m with _|m
    · simp at hm; omega
    · cases m <;> simp_all
  have high := Nat.mul_le_mul_left b hm2
  omega

theorem two_cycle {a b : ℕ} (ab : Step a b) (ba : Step b a) (lt : a<b) :
    a = 3 ∧ b = 5 := by
  have ha := ba.1.two_le
  have eb := upward (by omega) ab lt
  have d : a ∣ 4*a-3 := by convert ba.2 using 1 <;> omega
  have d3 : a ∣ 3 := by
    have eq : 4*a = (4*a-3)+3 := by omega
    have h : a ∣ (4*a-3)+3 := eq ▸ (dvd_mul_left a 4)
    exact (Nat.dvd_add_right d).mp h
  have opts := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp d3
  omega

theorem small_core {a b : ℕ} (ha : a=3 ∨ a=5) (step : Step a b) : b=3 ∨ b=5 := by
  have hp := step.1
  have dv := step.2
  rcases ha with rfl|rfl
  · have eq := (Nat.dvd_prime (by decide : Nat.Prime (2*3-1))).mp dv
    have := hp.two_le
    omega
  · have m : b ∈ Nat.divisors 9 := Nat.mem_divisors.mpr ⟨dv,by decide⟩
    have table : Nat.divisors 9 = {1,3,9} := by decide
    rw [table] at m
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> norm_num at *

theorem one_step_core {p : ℕ} (hp : p.Prime)
    (smooth : ∀ q : ℕ, Step p q → q = 3 ∨ q = 5) :
    Reach p = ({p,3,5} : Set ℕ) := by
  have nontriv : 2*p-1 ≠ 1 := by have := hp.two_le; omega
  obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd nontriv
  have reach : q ∈ Reach p := Relation.ReflTransGen.single ⟨hq,dv⟩
  have s35 : Step 3 5 := by constructor <;> decide
  have s53 : Step 5 3 := by constructor <;> decide
  ext x
  constructor
  · intro hx
    induction hx with
    | refl => simp
    | tail _ step ih =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ih ⊢
      rcases ih with rfl|h
      · exact Or.inr (smooth _ step)
      · exact Or.inr (small_core h step)
  · intro hx
    rcases (show x=p ∨ x=3 ∨ x=5 by simpa using hx) with rfl|rfl|rfl
    · exact Relation.ReflTransGen.refl
    · rcases smooth q ⟨hq,dv⟩ with rfl|rfl
      · exact reach
      · exact reach.tail s53
    · rcases smooth q ⟨hq,dv⟩ with rfl|rfl
      · exact reach.tail s35
      · exact reach

end PrimeFactorOrbits
#print axioms PrimeFactorOrbits.two_cycle
#print axioms PrimeFactorOrbits.one_step_core
