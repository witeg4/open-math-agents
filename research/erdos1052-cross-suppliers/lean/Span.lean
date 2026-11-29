import Mathlib

namespace TwoCoreSpan

def span (P : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => span P start n && P (start+n)

theorem sound {P : ℕ → Bool} {start len : ℕ} (ok : span P start len=true) :
    ∀ (i : ℕ), start ≤ i → i < start + len → P i = true := by
  induction len with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    intro i lo hi
    by_cases eqn : i=start+n
    · simpa [eqn] using b
    · exact ih a i lo (by omega)

theorem append (P : ℕ → Bool) (start a b : ℕ)
    (x : span P start a=true) (y : span P (start+a) b=true) : span P start (a+b)=true := by
  induction b with
  | zero => simpa using x
  | succ b ih =>
    obtain ⟨yl,yr⟩ := Bool.and_eq_true_iff.mp y
    apply Bool.and_eq_true_iff.mpr
    exact ⟨ih yl,by simpa [Nat.add_assoc] using yr⟩
end TwoCoreSpan
