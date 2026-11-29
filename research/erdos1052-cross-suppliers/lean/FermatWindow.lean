import Records
import Span

namespace TwoCoreFermatWindow
open TwoCoreLedger

def tower (z : ℕ) : ℕ → ℕ
  | 0 => 2%z
  | k+1 => let x:=tower z k; x*x%z

theorem tower_eq (z k : ℕ) : tower z k=2^(2^k)%z := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    rw [tower,ih,←Nat.mul_mod,pow_succ 2,pow_mul,pow_two]

def clear (z : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | len+1,x => decide ((x+1)%z≠0) && clear z len (x*x%z)

theorem no_hit {z len a : ℕ} (ok : clear z len (tower z a)=true) :
    ∀ j, j<len → ¬ z∣Nat.fermatNumber (a+j) := by
  induction len generalizing a with
  | zero => omega
  | succ len ih =>
    obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp ok
    intro j bound
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      rw [Nat.dvd_iff_mod_eq_zero]
      change (2^(2^a)+1)%z≠0
      have miss := of_decide_eq_true now
      simpa only [tower_eq,Nat.mod_add_mod] using miss
    | succ j =>
      have nxt := ih (a:=a+1) later j (by omega)
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using nxt

def candidate (u : ℕ) := 1+4194304*(3*u+1)

def clears (u : ℕ) : Bool :=
  let z:=candidate u
  let d:=Nat.gcd z 2305567963945518424753102147331756070
  if z=167772161 ∨ z=2748779069441 ∨ (1<d ∧ d<z ∧ z%d=0) then true else clear z 20 (tower z 20)

theorem param {z v : ℕ} (eqn : z=1+4194304*v) (res : z%3=2) :
    candidate (v/3)=z := by
  have h : (1+v)%3=2 := by
    rw [eqn,show 1+4194304*v=(1+v)+(1398101*v)*3 by ring,Nat.add_mul_mod_self_right] at res
    exact res
  have form : 3*(v/3)+1=v := by clear eqn res; omega
  unfold candidate
  rw [form,eqn]

theorem factor_of_check {z t : ℕ} (h : (tower z t+1)%z=0) : z∣Nat.fermatNumber t := by
  apply Nat.dvd_of_mod_eq_zero
  simpa only [tower_eq,Nat.mod_add_mod,Nat.fermatNumber] using h

theorem factor36 : 2748779069441∣Nat.fermatNumber 36 :=
  factor_of_check (by decide +kernel)

set_option maxHeartbeats 1100000 in
theorem only {z t : ℕ} (pr : z.Prime) (lo : 54525953≤z) (res : z%3=2) (tz : 20≤t)
    (fd : z∣Nat.fermatNumber t) (ne36 : t≠36) (small : z<2^42)
    (cover : ∀ i < 349526, clears i=true) : z=167772161 := by
  obtain ⟨k,eqn⟩ := Nat.fermat_primeFactors_one_lt t z (by omega) pr fd
  have d : 2^22∣2^(t+2) := pow_dvd_pow 2 (by omega)
  have zz : z-1=k*2^(t+2) := by omega
  obtain ⟨v,hv⟩ : 2^22∣z-1 := zz ▸ d.trans (dvd_mul_left _ _)
  norm_num at hv
  have zeq : z=1+4194304*v := calc
    z = (z-1)+1 := (Nat.sub_add_cancel (by omega)).symm
    _ = 1+4194304*v := by rw [hv,Nat.add_comm]
  have cu : candidate (v/3)=z := param zeq res
  have ui : v/3<349526 := by
    have vlow : 4194304*v<4194304*1048576 := by
      change 4194304*v<4398046511104
      rw [←hv]
      exact lt_of_le_of_lt (Nat.sub_le _ _) small
    have vmax := Nat.lt_of_mul_lt_mul_left vlow
    clear pr lo res tz fd ne36 small cover eqn d zz hv zeq cu
    omega
  have test := cover (v/3) ui
  unfold clears at test
  dsimp only at test
  rw [cu] at test
  split at test
  · rename_i cases
    rcases cases with same|exception|⟨lb,ub,div⟩
    · exact same
    · rw [exception] at fd
      have both := Nat.dvd_gcd fd factor36
      rw [(Nat.coprime_fermatNumber_fermatNumber ne36).gcd_eq_one] at both
      exact False.elim ((by decide : ¬2748779069441∣1) both)
    · rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero div) with one|same <;> omega
  · exfalso
    have kpos : 0<k := by
      by_contra! hp
      have kz : k=0 := by omega
      simp [kz] at eqn
      omega
    have step : 2^(t+2)≤z-1 := by
      rw [zz]
      simpa using Nat.mul_le_mul_right (2^(t+2)) kpos
    have tl : t<40 := by
      by_contra! opp
      have bound := Nat.pow_le_pow_right (by decide : 0<2) (show 42≤t+2 by omega)
      exact (Nat.not_le_of_gt small) (bound.trans (step.trans (Nat.sub_le _ _)))
    have gap : t-20<20 := by clear * - tl; omega
    have index : 20+(t-20)=t := by clear * - tz; omega
    have nah := no_hit test (t-20) gap
    rw [index] at nah
    exact nah fd
#print axioms only
end TwoCoreFermatWindow
