import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace TwoCoreBand
def labels : List ℕ := [31, 223, 607, 3967, 7933, 8191, 16381, 19423]
def candidates : List ℕ := [3967, 7933, 8191, 16381, 19423]
def boundProduct : ℕ := 11277127330466191314466931769344

theorem twoPower : 2^15∣boundProduct := by decide +kernel
theorem label_divides {q : ℕ} (hq : q∈labels) : q∣boundProduct := by
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def hint (p : ℕ) : ℕ := if p=2427 then 3 else if p=3567 then 3 else if p=3966 then 2 else if p=4095 then 3 else if p=4855 then 5 else if p=6912 then 2 else if p=7135 then 5 else if p=7932 then 2 else if p=7935 then 3 else if p=8190 then 2 else if p=9711 then 3 else if p=13825 then 5 else if p=14271 then 3 else if p=15865 then 5 else if p=15867 then 3 else if p=15871 then 59 else if p=16380 then 2 else if p=16383 then 3 else if p=18816 then 2 else if p=19422 then 2 else 1

def classify (p : ℕ) : Bool :=
  decide (p<2100 ∨ 24989<p ∨ boundProduct%(p+1)≠0 ∨ p∈candidates ∨
    (1<hint p ∧ hint p<p ∧ p%hint p=0))

def block : ℕ → ℕ → Bool
  | 0,s => classify s
  | k+1,s => block k s && block k (s+2^k)

theorem covers {k s p : ℕ} (hs : s≤p) (hp : p<s+2^k) (yes : block k s=true) :
    classify p=true := by
  induction k generalizing s with
  | zero =>
    have same : p=s := by simp at hp; omega
    simpa [same,block] using yes
  | succ k ih =>
    have both : block k s=true ∧ block k (s+2^k)=true := by simpa only [block,Bool.and_eq_true] using yes
    obtain ⟨left,right⟩ := both
    by_cases h : p<s+2^k
    · exact ih hs h left
    · apply ih (s:=s+2^k) (by omega) _ right
      rw [pow_succ] at hp
      omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : block 15 0=true := by decide +kernel

theorem arithmetic {p : ℕ} (pr : p.Prime) (lo : 2100≤p) (hi : p≤24989)
    (div : p+1∣boundProduct) : p∈candidates := by
  have bound : p<0+2^15 := by norm_num; omega
  have result := of_decide_eq_true (covers (s:=0) (Nat.zero_le _) bound checked)
  change p<2100 ∨ 24989<p ∨ boundProduct%(p+1)≠0 ∨ p∈candidates ∨ _ at result
  rcases result with h|h|h|h|⟨gt,lt,zero⟩
  · omega
  · omega
  · exact (h (Nat.mod_eq_zero_of_dvd div)).elim
  · exact h
  · rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero zero) with h|h <;> omega

#print axioms arithmetic
end TwoCoreBand
