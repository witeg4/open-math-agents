import EvenComponent

namespace EightSeed

/-- If the large component supplies W, its exponent uses the exact dyadic
valuation at which the base first reaches minus one modulo W. -/
theorem dyadic {b e k : ℕ}
    (root : 65537∣b^(2^k)+1) (full : 65537∣b^e+1) :
    ∃ t : ℕ,Odd t ∧ e=2^k*t := by
  letI : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let x := (b:ZMod 65537)
  have neg {v : ℕ} (d : 65537∣b^v+1) : x^v = -1 := by
    have eqn := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at eqn
    exact eq_neg_of_add_eq_zero_left eqn
  have hx := neg root
  have ord : orderOf x=2^(k+1) := orderOf_eq_prime_pow (p:=2) (n:=k)
    (by rw [hx];decide) (by rw [pow_succ,pow_mul,hx];norm_num)
  have finite : IsOfFinOrder x := orderOf_pos_iff.mp (by rw [ord]; positivity)
  have congr := finite.pow_inj_mod.mp ((neg full).trans hx.symm)
  have pos : 0<2^k := Nat.two_pow_pos _
  rw [ord,pow_succ,Nat.mod_eq_of_lt (show 2^k<2^k*2 by omega)] at congr
  have div := Nat.div_add_mod e (2^k*2)
  refine ⟨2*(e/(2^k*2))+1,⟨_,rfl⟩,?_⟩
  calc
    e=(2^k*2)*(e/(2^k*2))+2^k := by rw [congr] at div;exact div.symm
    _=2^k*(2*(e/(2^k*2))+1) := by ring

theorem blocked {b e k : ℕ} (root : 65537∣b^(2^k)+1) (nonlift : ¬65537^2∣b^(2^k)+1)
    (res : b%6=1 ∨ b%6=5) (even : Even (2^k))
    (unique : ∀ q : ℕ,q.Prime → q≠2 → q%3=2 → q∣b^e+1 → q∣b^(2^k)+1 → q=65537) :
    ¬65537∣b^e+1 := by
  intro full
  obtain ⟨t,odd,et⟩ := dyadic root full
  have edge := odd.nat_add_dvd_pow_add_pow (b^(2^k)) 1
  rw [one_pow,←pow_mul,←et] at edge
  exact nonlift (EightEvenComponent.square_required res even (by norm_num : Nat.Prime 65537)
    (by decide) (by decide) root (fun q pr h2 r d => unique q pr h2 r (d.trans edge) d))
end EightSeed
