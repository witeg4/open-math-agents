import Mathlib.NumberTheory.Fermat
import Mathlib

namespace EightPair
open Finset

theorem residue_prime {n : ℕ} (h : n%3=2) : ∃ p : ℕ,p.Prime ∧ p∣n ∧ p%3=2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl _,h⟩
  | mul a b ha hb =>
    rw [Nat.mul_mod] at h
    have c : a%3=2 ∨ b%3=2 := by
      by_contra! neither
      have ca : a%3=0 ∨ a%3=1 := by omega
      have cb : b%3=0 ∨ b%3=1 := by omega
      rcases ca with ca|ca <;> rcases cb with cb|cb <;> rw [ca,cb] at h <;> omega
    rcases c with c|c
    · obtain ⟨p,hp,da,r⟩ := ha c
      exact ⟨p,hp,da.trans (dvd_mul_right a b),r⟩
    · obtain ⟨p,hp,db,r⟩ := hb c
      exact ⟨p,hp,db.trans (dvd_mul_left b a),r⟩

theorem paired {N p : ℕ} (rN : N%3=1) (rp : p%3=2) (d : p∣N) (sq : ¬p^2∣N) :
    ∃ s : ℕ,s.Prime ∧ s∣N ∧ s%3=2 ∧ s≠p := by
  obtain ⟨v,hv⟩ := d
  have rv : v%3=2 := by
    rw [hv,Nat.mul_mod,rp] at rN
    omega
  obtain ⟨s,sp,sv,sr⟩ := residue_prime rv
  refine ⟨s,sp,sv.trans (hv ▸ dvd_mul_left _ _),sr,?_⟩
  rintro rfl
  apply sq
  rw [hv,pow_two]
  exact Nat.mul_dvd_mul_left _ sv

def tower (x k m : ℕ) : ℕ := match k with
  | 0 => x%m
  | i+1 => let y:=tower x i m; y*y%m

theorem tower_eq (x k m : ℕ) : tower x k m=x^(2^k)%m := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    simp only [tower,ih,pow_succ (2:ℕ),pow_mul,pow_two,Nat.mod_mul_mod,Nat.mul_mod_mod]

def clears (k b i : ℕ) : Bool :=
  let s:=1+2^(k+1)*(i+1)
  decide (b<s ∨ s%3≠2 ∨ tower 65537 k s+1≠s)

theorem no_small {k s : ℕ} (pr : s.Prime) (odd : s≠2) (res : s%3=2)
    (div : s∣65537^(2^k)+1) (ok : (List.range (94465/2^(k+1)+1)).all (clears k 94465)=true) :
    94465<s := by
  by_contra! small
  obtain ⟨u,hu⟩ := Nat.pow_pow_add_primeFactors_one_lt pr odd div
  have positive : 0<u := by
    by_contra! z
    have zero : u=0 := by omega
    rw [zero, zero_mul, zero_add] at hu
    exact pr.ne_one hu
  let i:=u-1
  have eqn : 1+2^(k+1)*(i+1)=s := by
    have iu : i+1=u := by dsimp [i]; omega
    rw [iu,Nat.mul_comm,Nat.add_comm]; exact hu.symm
  have bound : i<94465/2^(k+1)+1 := by
    have ht : u*2^(k+1)≤94465 := by omega
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ht
    dsimp [i];omega
  have pass:=List.all_eq_true.mp ok i (List.mem_range.mpr bound)
  simp only [clears,eqn,decide_eq_true_eq] at pass
  have sp := pr.pos
  have size := Nat.mod_lt (65537^(2^k)) sp
  have same := Nat.mod_eq_zero_of_dvd div
  rw [Nat.add_mod] at same
  rw [tower_eq] at pass
  rcases pass with impossible|no|bad
  · omega
  · exact no res
  · apply bad
    have one : 1%s=1 := Nat.mod_eq_of_lt pr.one_lt
    rw [one] at same
    have rem := Nat.dvd_of_mod_eq_zero same
    have pos : 0<65537^(2^k)%s+1 := by omega
    have upto := Nat.le_of_dvd pos rem
    omega

set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem table4 : (List.range (94465/2^(4+1)+1)).all (clears 4 94465)=true := by decide +kernel
theorem table8 : (List.range (94465/2^(8+1)+1)).all (clears 8 94465)=true := by decide +kernel
theorem table11 : (List.range (94465/2^(11+1)+1)).all (clears 11 94465)=true := by decide +kernel
theorem table12 : (List.range (94465/2^(12+1)+1)).all (clears 12 94465)=true := by decide +kernel
#print axioms no_small
end EightPair
