import Mathlib

namespace MultiSpacing
/-- Two large odd prime successors divisible by 2q cannot be 2q and 4q:
one of the proposed primes would be a multiple of three. -/
theorem six {p r q : ℕ} (qp : q.Prime) (qlo : 5≤q) (pp : p.Prime) (rp : r.Prime)
    (lt : p<r) (hp : 2*q∣p+1) (hr : 2*q∣r+1) :
    6*q≤r+1 ∧ (q%3=2 → 4*q≤p+1) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hr
  have apos : 1≤a := by
    by_contra! z
    have az : a=0 := by omega
    simp [az] at ha
  have ab : a<b := by
    by_contra! rev
    have bad := Nat.mul_le_mul_left (2*q) rev
    omega
  have pl : 3<p := by
    have low:=Nat.mul_le_mul_left (2*q) apos
    omega
  have rl : 3<r := by omega
  have pn : ¬3∣p := by intro hd; rcases (Nat.dvd_prime pp).mp hd with he|he <;> omega
  have rn : ¬3∣r := by intro hd; rcases (Nat.dvd_prime rp).mp hd with he|he <;> omega
  have qn : ¬3∣q := by intro hd; rcases (Nat.dvd_prime qp).mp hd with he|he <;> omega
  constructor
  · have three : 3≤b := by
      by_contra! small
      have one : a=1 := by omega
      have two : b=2 := by omega
      rw [one,mul_one] at ha
      rw [two] at hb
      have rem : q%3=1 ∨ q%3=2 := by omega
      obtain oneq|twoq := rem
      · apply rn
        exact ⟨4*(q/3)+1,by omega⟩
      · apply pn
        exact ⟨2*(q/3)+1,by omega⟩
    have large := Nat.mul_le_mul_left (2*q) three
    omega
  · intro res
    have two : 2≤a := by
      by_contra! small
      have one : a=1 := by omega
      rw [one,mul_one] at ha
      apply pn
      exact ⟨2*(q/3)+1,by omega⟩
    have large := Nat.mul_le_mul_left (2*q) two
    omega
#print axioms six
end MultiSpacing
