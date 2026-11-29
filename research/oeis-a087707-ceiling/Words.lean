import Mathlib

namespace CeilingWords

def g (x : ℕ) : ℕ := (5*x+2)/3

def EqualWord (L x y : ℕ) : Prop :=
  ∀ j < L, (g^[j] x)%3 = (g^[j] y)%3

theorem one (x : ℕ) : 3*g x = 5*x + x%3 := by unfold g; omega

theorem balance {L x y : ℕ} (xy : x ≤ y) (h : EqualWord L x y) :
    3^L * (g^[L] y - g^[L] x) = 5^L * (y-x) := by
  induction L generalizing x y with
  | zero => simp
  | succ L ih =>
    have eq : x%3=y%3 := by simpa using h 0 (by omega)
    have step : 3*(g y-g x)=5*(y-x) := by have := one x; have := one y; omega
    have mono : g x ≤ g y := by unfold g; omega
    have nxt : EqualWord L (g x) (g y) := by
      intro j hj
      simpa only [Function.iterate_succ_apply] using h (j+1) (by omega)
    have b := ih mono nxt
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,pow_succ,pow_succ]
    calc
      _ = 3*(3^L*(g^[L] (g y)-g^[L] (g x))) := by ring
      _ = 3*(5^L*(g y-g x)) := by rw [b]
      _ = 5^L*(3*(g y-g x)) := by ring
      _ = _ := by rw [step]; ring

theorem separation {L x y : ℕ} (xy : x ≤ y) (h : EqualWord L x y) : 3^L ∣ y-x := by
  have cop : Nat.Coprime (3^L) (5^L) := (show Nat.Coprime 3 5 by decide).pow _ _
  apply cop.dvd_of_dvd_mul_left
  exact ⟨_,(balance xy h).symm⟩

theorem distinct {L x y : ℕ} (lt : x<y) (span : y-x<3^L) : ¬EqualWord L x y := by
  intro same
  exact (Nat.not_dvd_of_pos_of_lt (by omega) span) (separation lt.le same)

theorem growth (n j : ℕ) : 3^j*(g^[j] n+1) ≤ 5^j*(n+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ,pow_succ]
    have st : 3*(g (g^[j] n)+1) ≤ 5*(g^[j] n+1) := by have := one (g^[j] n); omega
    calc
      _ = 3^j*(3*(g (g^[j] n)+1)) := by ring
      _ ≤ 3^j*(5*(g^[j] n+1)) := Nat.mul_le_mul_left _ st
      _ = 5*(3^j*(g^[j] n+1)) := by ring
      _ ≤ 5*(5^j*(n+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem increasing {n : ℕ} (pos : 0<n) : StrictMono (fun j : ℕ => g^[j] n) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have stay : n ≤ g^[j] n := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans ((show ∀ x : ℕ, x ≤ g x by intro x; unfold g; omega) _)
  rw [Function.iterate_succ_apply']
  have : 0 < g^[j] n := by omega
  exact (show ∀ x : ℕ, 0<x → x<g x by intro x hx; unfold g; omega) _ this

end CeilingWords
