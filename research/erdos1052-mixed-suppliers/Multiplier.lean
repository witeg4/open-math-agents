import Mathlib

namespace MixedMultiplier

private theorem reflect {p q u e : ℕ} (factor : q*u=p+1) (ret : p∣q^e+1) : p∣u^e+1 := by
  have zero := (ZMod.natCast_eq_zero_iff (q^e+1) p).mpr ret
  have eqn := congrArg (fun v : ℕ => (v:ZMod p)) factor
  push_cast at zero eqn
  simp only [ZMod.natCast_self,zero_add] at eqn
  have prod := congrArg (fun t : ZMod p => t*(u:ZMod p)^e) zero
  simp only [add_mul,one_mul,zero_mul,←mul_pow,eqn,one_pow] at prod
  apply (ZMod.natCast_eq_zero_iff (u^e+1) p).mp
  push_cast
  simpa only [add_comm] using prod

/-- At a fixed even supplier multiplier u=(p+1)/q and exponent e, all returning p
are among the prime divisors of u^e+1. The converse divisibility holds as well. -/
theorem iff_dvd {p q u e : ℕ} (factor : q*u=p+1) : p∣q^e+1 ↔ p∣u^e+1 :=
  ⟨reflect factor,reflect (by simpa [mul_comm] using factor)⟩

end MixedMultiplier
