import Mathlib

namespace MultiCubic
def cycl (v : ℕ) := v*v+v+1

theorem small_mod (v m : ℕ)
    (table : (List.range m).all (fun k => decide (cycl k%m≠0))=true) (hm : 0 < m) :
    ¬m∣cycl v := by
  have h := of_decide_eq_true (List.all_eq_true.mp table (v%m) (List.mem_range.mpr (Nat.mod_lt _ hm)))
  have a : v ≡ v%m [MOD m] := (Nat.mod_modEq v m).symm
  have same : cycl v ≡ cycl (v%m) [MOD m] := ((a.mul a).add a).add_right 1
  change cycl v%m=cycl (v%m)%m at same
  exact fun dv => h (Eq.trans same.symm (Nat.mod_eq_zero_of_dvd dv))

theorem prime_away {m : ℕ} (big : 3 < m) (sq : ¬9∣m) :
    ∃ s : ℕ, s.Prime ∧ s≠3 ∧ s∣m := by
  by_cases three : 3∣m
  · obtain ⟨k,hk⟩ := three
    have kp : k≠1 := by omega
    have div := Nat.minFac_dvd k
    refine ⟨k.minFac,Nat.minFac_prime kp,?_,div.trans (hk ▸ dvd_mul_left k 3)⟩
    intro eqn
    rw [eqn] at div
    have fail := Nat.mul_dvd_mul_left 3 div
    exact sq (by simpa only [hk] using fail)
  · exact ⟨m.minFac,Nat.minFac_prime (by omega),fun eqn => three (eqn ▸ Nat.minFac_dvd m),Nat.minFac_dvd m⟩

theorem primitive {q s : ℕ} (large : 5≤q) (sp : s.Prime) (s3 : s≠3)
    (div : s∣cycl (q-1)) :
    3 < s ∧ s∣q^3+1 ∧ 6∣s-1 ∧ orderOf (q : ZMod s)=6 := by
  let v:=q-1
  have qe : q=v+1 := by dsimp [v]; omega
  have dv : s∣cycl v := div
  have s2 : s≠2 := fun eqn => small_mod v 2 (by decide) (by decide) (eqn ▸ dv)
  have big : 2 < s := lt_of_le_of_ne sp.two_le s2.symm
  letI : Fact s.Prime := ⟨sp⟩
  letI : Fact (2 < s) := ⟨big⟩
  let x : ZMod s := q
  have hx : x^2-x+1=0 := by
    have raw := (ZMod.natCast_eq_zero_iff (cycl v) s).mpr dv
    simp only [cycl,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at raw
    dsimp only [x]; rw [qe]; push_cast
    linear_combination raw
  have h3 : x^3= -1 := by linear_combination (x+1)*hx
  have h6 : x^6=1 := by rw [show 6=3*2 by decide,pow_mul,h3]; norm_num
  have nonzero : x≠0 := by intro z; rw [z] at hx; simp at hx
  have thr : (3 : ZMod s)≠0 := by
    intro h
    have ds := (ZMod.natCast_eq_zero_iff 3 s).mp (by simpa using h)
    exact s3 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_three).mp ds)
  have h2 : x^2≠1 := by
    intro one
    have eqn : x=2 := by linear_combination one-hx
    rw [eqn] at one
    exact thr (by linear_combination one)
  have ord : orderOf x=6 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) h6
    intro d dp hd
    have pair : d∣2*3 := hd
    rcases dp.dvd_mul.mp pair with two|three
    · have eqn := (Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp two
      subst d
      change x^3≠1
      rw [h3]
      intro fail
      have bad : (2:ZMod s)=0 := by linear_combination -fail
      have ds := (ZMod.natCast_eq_zero_iff 2 s).mp (by simpa using bad)
      exact s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp ds)
    · have eqn := (Nat.prime_dvd_prime_iff_eq dp Nat.prime_three).mp three
      subst d
      exact h2
  have divides := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [ord] at divides
  have seed : s∣q^3+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast; change x^3+1=0; rw [h3]; ring)
  exact ⟨by omega,seed,divides,ord⟩

theorem outgoing {q : ℕ} (large : 5≤q) : ∃ s : ℕ,
    s.Prime ∧ 3 < s ∧ s∣q^3+1 ∧ 6∣s-1 ∧ orderOf (q : ZMod s)=6 := by
  let v:=q-1
  have qe : q=v+1 := by dsimp [v]; omega
  have lo : 3 < cycl v := by
    have : 4≤v := by omega
    change 3 < v*v+v+1
    omega
  obtain ⟨s,sp,s3,dv⟩ := prime_away lo (small_mod v 9 (by decide) (by decide))
  exact ⟨s,sp,primitive large sp s3 dv⟩
#print axioms outgoing
end MultiCubic
