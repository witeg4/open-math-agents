import Runs
namespace CeilingRuns

def back (z : ℕ) : ℕ := 3^(padicValNat 5 z)*(z/5^(padicValNat 5 z))
def previous (y : ℕ) : ℕ := back (back (y-1)+1)

theorem back_strip {y : ℕ} (hy : 0<y) (h5 : ¬5∣y) : back (strip y)=y := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let a:=v y
  let q:=y/3^a
  have eq : 3^a*q=y := Nat.mul_div_cancel' (pow_padicValNat_dvd (p:=3) (n:=y))
  have qp : q ≠ 0 := by intro h;rw [h,mul_zero] at eq;omega
  have nd : ¬5∣q := fun h => h5 (eq ▸ h.mul_left _)
  have e : padicValNat 5 (5^a*q)=a := by
    rw [padicValNat.mul (by positivity) qp,padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd nd,add_zero]
  unfold back
  change 3^(padicValNat 5 (5^a*q))*((5^a*q)/5^(padicValNat 5 (5^a*q)))=y
  rw [e,Nat.mul_div_cancel_left _ (by positivity)]
  exact eq

theorem composite_five {y : ℕ} (hy : 0<y) (hd : 3∣y) : 5∣strip y := by
  have ha : 0<v y := one_le_padicValNat_of_dvd (p:=3) (by omega) hd
  exact (dvd_pow_self 5 (by omega : v y≠0)).mul_right _

theorem lower_strip (y : ℕ) : y ≤ strip y := by
  have eq : 3^(v y)*(y/3^(v y))=y := Nat.mul_div_cancel' (pow_padicValNat_dvd (p:=3) (n:=y))
  calc
    y = _ := eq.symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3≤5) _)

theorem back_turn {y : ℕ} (hy : 0<y) (h3 : 3∣y) (h5 : ¬5∣y) : previous (turn y)=y := by
  have div := composite_five hy h3
  have lo := lower_strip y
  have p : 0<strip y-1 := by omega
  have no : ¬5∣strip y-1 := by omega
  unfold previous turn
  rw [Nat.add_sub_cancel,back_strip p no,show strip y-1+1=strip y by omega,back_strip hy h5]

theorem no_merge {y z : ℕ} (hy : 0<y) (hz : 0<z) (yd : 3∣y) (zd : 3∣z)
    (y5 : ¬5∣y) (z5 : ¬5∣z) (eq : turn y=turn z) : y=z :=
  (back_turn hy yd y5).symm.trans ((congrArg previous eq).trans (back_turn hz zd z5))

end CeilingRuns
