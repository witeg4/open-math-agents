import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/- The odd geometric quotient and residue-prime argument follow E1052Multiplicity from the exponent-eleven reduction. -/
namespace OddSeedLayer

private lemma odd_power_mod_three (x k : ℕ) (hx : x%3=2) : x^(2*k+1)%3=2 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega, pow_add, Nat.mul_mod, ih]
    have h2 : x^2%3=1 := by rw [Nat.pow_mod,hx]
    rw [h2]

/-- For odd r and x ≡ −1 modulo three, the odd geometric quotient
(x^r + 1)/(x+1) is congruent to r modulo three. -/
theorem odd_quotient (x r : ℕ) (hx : x%3=2) (hr : r%2=1) :
    ∃ c, x^r+1=(x+1)*c ∧ c%3=r%3 := by
  obtain ⟨k,rfl⟩ : ∃ k, r=2*k+1 := ⟨r/2,by omega⟩
  induction k with
  | zero => exact ⟨1,by simp,by decide⟩
  | succ k ih =>
    obtain ⟨c,hc,hm⟩ := ih (by omega)
    refine ⟨c+x^(2*k+1)*(x-1),?_,?_⟩
    · have hsub : x-1+1=x := by omega
      rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,mul_add,←hc]
      nlinarith [congrArg (fun v => x^(2*k+1)*x*v) hsub,
        congrArg (fun v => x^(2*k+1)*v) hsub]
    · rw [Nat.add_mod, Nat.mul_mod,odd_power_mod_three x k hx,hm]
      have hx' : (x-1)%3=1 := by omega
      rw [hx']
      omega

/-- The mod-three prime witness from the existing Erdos1052 reductions. -/
private theorem exists_two (n : ℕ) : n%3=2 → ∃ p, p.Prime ∧ p∣n ∧ p%3=2 := by
  induction n using Nat.recOnMul with
  | zero => norm_num
  | one => norm_num
  | prime p hp => intro h; exact ⟨p,hp,dvd_rfl,h⟩
  | mul a b ha hb =>
    intro h
    rw [Nat.mul_mod] at h
    have am := Nat.mod_lt a (by decide : 0<3)
    have bm := Nat.mod_lt b (by decide : 0<3)
    have e : a%3=2 ∨ b%3=2 := by
      by_contra! hn
      have a01 : a%3=0 ∨ a%3=1 := by omega
      have b01 : b%3=0 ∨ b%3=1 := by omega
      rcases a01 with aa | aa <;> rcases b01 with bb | bb <;> simp [aa,bb] at h
    rcases e with ea | eb
    · obtain ⟨p,hp,dv,ep⟩ := ha ea
      exact ⟨p,hp,dv.trans (dvd_mul_right _ _),ep⟩
    · obtain ⟨p,hp,dv,ep⟩ := hb eb
      exact ⟨p,hp,dv.trans (dvd_mul_left _ _),ep⟩


private theorem frobenius {p : ℕ} [Fact p.Prime] (x : ZMod p) (k : ℕ) :
    x^(p^k)=x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]

private theorem negative_root {q m : ℕ} (om : Odd m) :
    q∣2^m+1 ↔ (-2:ZMod q)^m=1 := by
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  rw [om.neg_pow]
  constructor <;> intro h <;> linear_combination -h

/-- Each occurrence of a prime ℓ ≡ 5 modulo 6 in an odd exponent has a
prime divisor of the seed whose residue is 2 modulo 3 and whose order for
the base -2 is precisely the corresponding power of ℓ. -/
theorem layer (l k : ℕ) (prime : l.Prime) (residue : l%3=2) (ol : Odd l) :
    ∃ q, q.Prime ∧ q%3=2 ∧ q∣2^(l^(k+1))+1 ∧
      orderOf (-2 : ZMod q)=l^(k+1) := by
  let x:=2^(l^k)
  have om : Odd (l^k) := ol.pow
  have hx : x%3=2 := by
    obtain ⟨b,hb⟩:=om
    rw [show x=2^(2*b+1) by dsimp [x]; rw [hb]]
    exact odd_power_mod_three 2 _ (by decide)
  obtain ⟨c,fac,cm⟩:=odd_quotient x l hx (Nat.odd_iff.mp ol)
  obtain ⟨q,qp,qc,qr⟩:=exists_two c (cm.trans residue)
  have rootEq : 2^(l^(k+1))+1=(x+1)*c := by simpa only [pow_succ l k,pow_mul,x] using fac
  have dv : q∣2^(l^(k+1))+1 := rootEq ▸ qc.trans (dvd_mul_left c (x+1))
  let : Fact q.Prime := ⟨qp⟩
  have rq := (negative_root (q:=q) (m:=l^(k+1)) ol.pow).mp dv
  have different : q≠l := by
    rintro rfl
    rw [frobenius] at rq
    have z : ((3:ℕ):ZMod q)=0 := by push_cast; linear_combination -rq
    have q3 := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff ..).mp z)
    omega
  have q2 : q≠2 := by
    rintro rfl
    have evenP : 2∣2^(l^(k+1)) := dvd_pow_self _ (pow_ne_zero _ prime.ne_zero)
    exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right evenP).mpr dv)
  have noOld : ¬q∣x+1 := by
    intro old
    have notx : ¬q∣x := fun hit => qp.not_dvd_one ((Nat.dvd_add_iff_right hit).mpr old)
    have nql : ¬q∣l := fun d => different ((Nat.prime_dvd_prime_iff_eq qp prime).mp d)
    have eq : (x^l+1).factorization q=(x+1).factorization q+l.factorization q := by
      simpa only [Nat.factorization_def _ qp,one_pow] using
        (padicValNat.pow_add_pow (x:=x) (y:=1) (qp.odd_of_ne_two q2) old notx ol)
    have c0 : c≠0 := by intro z; rw [z,mul_zero] at fac; omega
    have splitF : ((x+1)*c).factorization q=(x+1).factorization q+c.factorization q := by
      rw [Nat.factorization_mul (Nat.succ_ne_zero x) c0,Finsupp.add_apply]
    have addEq : (x+1).factorization q+c.factorization q =
        (x+1).factorization q+l.factorization q := splitF.symm.trans ((congrArg (fun v : ℕ => v.factorization q) fac.symm).trans eq)
    have cf := Nat.add_left_cancel addEq
    exact (ne_of_gt (qp.factorization_pos_of_dvd c0 qc))
      (cf.trans (Nat.factorization_eq_zero_of_not_dvd nql))
  have full := orderOf_dvd_of_pow_eq_one rq
  obtain ⟨j,hj,oj⟩ := (Nat.dvd_prime_pow prime).mp full
  refine ⟨q,qp,qr,dv,?_⟩
  by_contra bad
  have lt : j≤k := by
    by_contra! h
    have eqj : j=k+1 := by omega
    exact bad (oj.trans (congrArg (fun u : ℕ => l^u) eqj))
  have small : orderOf (-2:ZMod q)∣l^k := oj ▸ pow_dvd_pow l lt
  exact noOld ((negative_root om).mpr (orderOf_dvd_iff_pow_eq_one.mp small))

#print axioms layer
end OddSeedLayer
