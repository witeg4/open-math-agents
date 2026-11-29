import Ledger
import Band

namespace TwoCoreBand
open Finset TwoCoreLedger

/-- A prime whose successor term is available has no new small odd factors
once every smaller ordinary prime has been classified. -/
theorem classify_one {n w z x : ℕ} (m : Model n w z) (xp : x.Prime) (xm : x∈n.primeFactors)
    (xlo : 2100≤x) (xhi : x≤w) (succ : x+1∣component n x)
    (smaller : ∀ q,q.Prime → q∈n.primeFactors → 2100≤q → q<x → q∈candidates) :
    x∈candidates := by
  have hi := xhi.trans m.whi
  apply arithmetic xp xlo hi
  apply (Nat.factorization_le_iff_dvd (by omega) (by decide : boundProduct≠0)).mp
  intro q
  by_cases div : q∣x+1
  · by_cases qp : q.Prime
    · by_cases two : q=2
      · subst q
        have bound := Nat.ordProj_dvd (x+1) 2
        have powle := Nat.le_of_dvd (by omega : 0<x+1) bound
        change 2^((x+1).factorization 2)≤x+1 at powle
        have lt : (x+1).factorization 2≤15 := by
          by_contra! bad
          have large := Nat.pow_le_pow_right (by decide : 0<2) (show 16≤(x+1).factorization 2 by omega)
          norm_num at large
          omega
        exact lt.trans ((Nat.prime_two.pow_dvd_iff_le_factorization (by decide : boundProduct≠0)).mp twoPower)
      · have even : 2∣x+1 := by
          obtain ⟨k,hk⟩ := xp.odd_of_ne_two (by omega)
          exact ⟨k+1,by omega⟩
        have div2 := (Nat.coprime_primes qp Nat.prime_two |>.mpr two).mul_dvd_of_dvd_of_dvd div even
        have half := Nat.le_of_dvd (by omega : 0<x+1) div2
        have below : q<x := by omega
        have qw : q≠w := by omega
        have qz : q≠z := by have := m.zlo; omega
        have dcomp := div.trans succ
        have qm := odd_enters m qp two (dcomp.trans (component_dvd m xm))
        have inside : q∈labels := by
          by_cases large : 2100≤q
          · have mem := smaller q qp qm large below
            simp only [labels,candidates,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
            tauto
          · have opts := m.below q qp (Nat.dvd_of_mem_primeFactors qm) (by omega)
            have no : q∉([3,5,7,19] : List ℕ) := fun h => saturated m xlo xm h dcomp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at no
            simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
            tauto
        have powle : (x+1).factorization q≤1 := by
          by_contra! h
          have sq := (qp.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mpr (show 2≤_ by omega)
          exact no_square m qp two qw qz ((sq.trans succ).trans (component_dvd m xm))
        exact powle.trans (qp.factorization_pos_of_dvd (by decide : boundProduct≠0) (label_divides inside))
    · simp [Nat.factorization_eq_zero_of_not_prime _ qp]
  · simp [Nat.factorization_eq_zero_of_not_dvd div]

theorem smaller_band {n w z q : ℕ} (m : Model n w z) (pr : q.Prime)
    (mem : q∈n.primeFactors) (lo : 2100≤q) (small : q<w) : q∈candidates := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have sz := m.whi
    have eqn := successor m pr (by omega) (by omega) (by have := m.zlo; omega) mem
    exact classify_one m pr mem lo small.le (by rw [eqn])
      (fun p pp pm pl less => ih p less pp pm pl (less.trans small))

theorem odd_band {n w z : ℕ} (m : Model n w z) (odd : Odd (n.factorization w)) : w∈candidates := by
  have ⟨wp,_,sq⟩ := (m.repeated w).mpr (Or.inl rfl)
  have wm := support m wp ((dvd_pow_self w (by decide : 2≠0)).trans sq)
  have div : w+1∣component n w := by
    simpa only [component,one_pow,Nat.add_comm] using odd.nat_add_dvd_pow_add_pow (x:=w) (y:=1)
  exact classify_one m wp wm m.wlo le_rfl div
    (fun _ pp pm pl less => smaller_band m pp pm pl less)

#print axioms odd_band
end TwoCoreBand
