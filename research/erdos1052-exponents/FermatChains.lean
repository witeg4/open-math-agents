import FermatOrder
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-! Successor chains for certified factors of a Fermat number. -/
namespace FermatChains
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Graph (t : ℕ) where
  support : Finset ℕ
  start (p : ℕ) (lo : 3<p) (hi : p<(2^(t+1)+1)^2) (hit : (FermatOrder.residue p t+1)%p=0) :
    p∈support
  child {p q : ℕ} (parent : p∈support) (prime : q.Prime) (large : 3<q) (edge : q∣p+1) :
    q∈support
  collision {p r q : ℕ} (left : p∈support) (right : r∈support) (ne : p≠r)
    (prime : q.Prime) (large : 3<q) (first : q∣p+1) (second : q∣r+1) : False
  square {p q : ℕ} (parent : p∈support) (prime : q.Prime) (large : 3<q) (edge : q^2∣p+1) :
    False

theorem make {n t : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (shape : padicValNat 2 n%2^(t+1)=2^t) : Nonempty (Graph t) := by
  let m := padicValNat 2 n
  have hs : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra ne
    exact r3 ((only r).mp ⟨pr,r2,(pr.pow_dvd_iff_le_factorization perfect.2.ne').mpr (by omega)⟩)
  have three : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (show 3∣3^2 by decide).trans ((only 3).mpr rfl).2.2,perfect.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one perfect three (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ q:ℕ, q.Prime → q∣3^(n.factorization 3) → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child,seed,unique,_,_,square,_,_⟩ := facts hP hK E
  change m%2^(t+1)=2^t at shape
  have sum := Nat.mod_add_div m (2^(t+1))
  rw [shape] at sum
  let v := 2*(m/2^(t+1))+1
  have odd : Odd v := ⟨_,rfl⟩
  have eq : m=(2^t)*v := by
    calc
      m = 2^t + 2^(t+1)*(m/2^(t+1)) := sum.symm
      _ = 2^t*v := by dsimp [v]; rw [pow_succ]; ring
  have out {q : ℕ} (large : 3<q) : q∉({3}:Finset ℕ) := by simp; omega
  refine ⟨⟨(n.primeFactors.erase 2).filter (fun q => q∉({3}:Finset ℕ)),?_,?_,?_,?_⟩⟩
  · intro p lo hi hit
    have pr := FermatOrder.certified (by omega : 2≤p) hi hit
    apply seed p pr (by omega) (out lo)
    change p∣2^m+1
    rw [eq,pow_mul]
    exact (FermatOrder.divides hit).trans
      (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^(2^t)) 1)
  · intro p q pm pr large edge
    exact child q pr (by omega) (out large) p pm edge
  · intro p r q pm rm ne pr large first second
    exact ne (unique q pr (by omega) (out large) p pm r rm first second)
  · intro p q pm pr large edge
    exact square q pr (by omega) (out large) p pm (by simpa [pow_two] using edge)

#print axioms make
end FermatChains
