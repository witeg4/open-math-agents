import Cofactors

namespace WindowReflection
open Nat Finset

theorem at_complement {p t X y : ℕ} (pp : p.Prime) (pos : 0<X) (period : p^t∣X)
    (yp : 0<y) (ys : y<p^t) : padicValNat p (X-y)=padicValNat p y := by
  have size:=Nat.le_of_dvd pos period
  apply WindowDemand.equal_from_powers (t:=t) pp (by omega) yp.ne' ys
  intro j jt
  have total : p^j∣(X-y)+y := by
    rw [Nat.sub_add_cancel (by omega)]
    exact (pow_dvd_pow p jt).trans period
  constructor
  · intro dv;exact (Nat.dvd_add_iff_right dv).mpr total
  · intro dv;rw [Nat.add_comm] at total;exact (Nat.dvd_add_iff_right dv).mpr total

theorem adjacent (p x : ℕ) [Fact p.Prime] :
    padicValNat p (x+1)+padicValNat p (centralBinom (x+1)) =
    padicValNat p 2 + padicValNat p (2*x+1)+padicValNat p (centralBinom x) := by
  have eqn := congrArg (padicValNat p) (Nat.succ_mul_centralBinom_succ x)
  simpa only [padicValNat.mul (Nat.succ_ne_zero _) (centralBinom_ne_zero _),
    padicValNat.mul (by positivity : 2*(2*x+1)≠0) (centralBinom_ne_zero _),
    padicValNat.mul (by decide : (2:ℕ)≠0) (Nat.succ_ne_zero _)] using eqn

/-- Reflect positive offsets about the multiple Pz. The two central valuations
and the valuation of the shift conserve the right-hand side throughout
the entire first half-block. -/
theorem reflect {p t X : ℕ} (pp : p.Prime) (xp : 0<X) (period : p^t∣X)
    (b : ℕ) (bp : 0<b) (half : 2*b ≤ p^t) :
    padicValNat p (centralBinom (X-b))+padicValNat p (centralBinom b)+padicValNat p b =
      padicValNat p (centralBinom X)+padicValNat p X := by
  let : Fact p.Prime := ⟨pp⟩
  have cap := Nat.le_of_dvd xp period
  have big : 0<2*X := by omega
  have multiple : p^t∣2*X := period.trans (dvd_mul_left X 2)
  induction b with
  | zero => omega
  | succ b ih =>
    have prev:=adjacent p (X-(b+1))
    have next:=adjacent p b
    rw [show X-(b+1)+1=X-b by omega,show 2*(X-(b+1))+1=2*X-(2*b+1) by omega] at prev
    have oddPart:=at_complement pp big multiple (by omega : 0<2*b+1) (by omega : 2*b+1<p^t)
    rw [oddPart] at prev
    by_cases bz : b=0
    · subst b
      simp at prev next ⊢
      omega
    · have c:=at_complement pp xp period (by omega : 0<b) (by omega : b<p^t)
      have old:=ih (by omega) (by omega)
      omega

theorem quotient {p t z b : ℕ} (pp : p.Prime) (zp : 0<z) (bp : 0<b) (half : 2*b≤p^t) :
    padicValNat p (centralBinom (p^t*z-b))+padicValNat p (centralBinom b)+padicValNat p b =
      padicValNat p (centralBinom z)+t+padicValNat p z := by
  let : Fact p.Prime := ⟨pp⟩
  have r:=reflect pp (Nat.mul_pos (pow_pos pp.pos _) zp) (dvd_mul_right (p^t) z) b bp half
  have sh:=WindowBlocks.no_boundary (p:=p) (t:=t) (u:=z) (r:=0) (by simp [pow_pos pp.pos])
  simp only [Nat.add_zero,Nat.centralBinom_zero,padicValNat_one_right] at sh
  rw [sh,padicValNat.mul (pow_pos pp.pos _).ne' zp.ne',padicValNat.pow,padicValNat.self pp.one_lt,mul_one] at r
  omega

#print axioms quotient
end WindowReflection
