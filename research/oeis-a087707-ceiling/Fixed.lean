import Runs
namespace CeilingRuns

theorem strip_idle {y : ℕ} (no : ¬3∣y) : strip y=y := by
  simp [strip,v,padicValNat.eq_zero_of_not_dvd no]

theorem strip_bound (y : ℕ) : y ≤ strip y := by
  have eq : 3^(v y)*(y/3^(v y))=y := Nat.mul_div_cancel' (pow_padicValNat_dvd (p:=3) (n:=y))
  calc
    y = _ := eq.symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3≤5) _)

theorem strip_strict {y : ℕ} (hy : 0<y) (hd : 3∣y) : y<strip y := by
  have hv : 0<v y := one_le_padicValNat_of_dvd (p:=3) (by omega) hd
  have eq : 3^(v y)*(y/3^(v y))=y := Nat.mul_div_cancel' (pow_padicValNat_dvd (p:=3) (n:=y))
  have pos : 0<y/3^(v y) := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at eq
    omega
  calc
    y = _ := eq.symm
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide : 3<5) (by omega : v y≠0)) pos

theorem turn_bound {y : ℕ} (hy : 0<y) : y ≤ turn y := by
  unfold turn
  have := strip_bound y
  have := strip_bound (strip y-1)
  omega

theorem idle_iff {y : ℕ} (hy : 1<y) : turn y=y ↔ y%3=2 := by
  by_cases d : 3∣y
  · have e:=strip_strict (by omega) d
    have f:=strip_bound (strip y-1)
    unfold turn
    omega
  · by_cases d' : 3∣y-1
    · have e:=strip_strict (by omega) d'
      rw [turn,strip_idle d]
      omega
    · rw [turn,strip_idle d,strip_idle d']
      omega

theorem preserves_even (y : ℕ) (hy : 0<y) (even : Even y) : Even (turn y) := by
  have par (z : ℕ) : strip z%2=z%2 := by
    have eq : 3^(v z)*(z/3^(v z))=z := Nat.mul_div_cancel' (pow_padicValNat_dvd (p:=3) (n:=z))
    have l := congrArg (fun k : ℕ => k%2) eq
    change (3^(v z)*(z/3^(v z)))%2=z%2 at l
    rw [Nat.mul_mod,Nat.pow_mod] at l
    change (5^(v z)*(z/3^(v z)))%2=z%2
    rw [Nat.mul_mod,Nat.pow_mod]
    simpa using l
  have p:=strip_bound y
  have a:=par y
  have b:=par (strip y-1)
  rw [Nat.even_iff] at even ⊢
  unfold turn
  omega

end CeilingRuns
