import Mathlib

/-! Prime powers in short windows dividing a central binomial coefficient.
The carry-count translation was used by Salofe in event PR 41144. -/
namespace KummerWindow
open Finset

theorem carries (p n : ℕ) (hp : p.Prime) :
    padicValNat p (Nat.centralBinom n) =
      ((Ico 1 (2*n+1)).filter (fun j => p^j≤2*(n%p^j))).card := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : n≤2*n)
      (lt_of_le_of_lt (Nat.log_le_self p (2*n)) (Nat.lt_succ_self _))]
  congr 1
  apply filter_congr
  intro j _
  rw [show 2*n-n=n by omega,two_mul]

/-- Under the single divisibility assumption, every prime power p^a dividing
n-i with p>2i has its square at most 2n. -/
theorem square_bound {p n i a : ℕ} (hp : p.Prime) (hi : i<n) (small : 2*i<p)
    (power : p^a∣n-i) (div : n-i∣Nat.centralBinom n) : p^(2*a)≤2*n := by
  let _ : Fact p.Prime := ⟨hp⟩
  have need : a≤padicValNat p (Nat.centralBinom n) :=
    (padicValNat_dvd_iff_le (Nat.centralBinom_pos n).ne').mp (power.trans div)
  rw [carries _ _ hp] at need
  by_contra! bad
  have apos : 0<a := by
    by_contra! no
    have zero : a=0 := by omega
    simp [zero] at bad
    omega
  have sub : (Ico 1 (2*n+1)).filter (fun j => p^j≤2*(n%p^j)) ⊆ Ioo a (2*a) := by
    intro j hj
    obtain ⟨range,carry⟩ := mem_filter.mp hj
    have jpos := (mem_Ico.mp range).1
    have lower : p≤p^j := by simpa using (Nat.pow_le_pow_right hp.pos jpos)
    have after : a<j := by
      by_contra! ja
      have d := (pow_dvd_pow p ja).trans power
      have eq : n%p^j=i := by
        have me := ((Nat.modEq_iff_dvd' hi.le).mpr d).symm
        simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : i<p^j)] using me
      rw [eq] at carry
      omega
    apply mem_Ioo.mpr
    refine ⟨after,?_⟩
    by_contra! ge
    have larger := Nat.pow_le_pow_right hp.pos ge
    have upper := Nat.mod_le n (p^j)
    omega
  have count := card_le_card sub
  rw [Nat.card_Ioo] at count
  omega

theorem block {p n k i a : ℕ} (hp : p.Prime) (kn : k<n) (ik : i≤k)
    (small : 2*i<p) (power : p^a∣n-i) (div : n.descFactorial (k+1)∣n.centralBinom) :
    p^(2*a)≤2*n := by
  rw [Nat.descFactorial_eq_prod_range] at div
  exact square_bound hp (by omega) small power
    ((dvd_prod_of_mem (fun j : ℕ => n-j) (mem_range.mpr (by omega : i<k+1))).trans div)

#print axioms square_bound
#print axioms block
end KummerWindow
