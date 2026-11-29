import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic

/-! Primality from a sufficiently large known power of two in a multiplicative order. -/
namespace FermatProth

def residue (n b : ℕ) : ℕ → ℕ
  | 0 => b%n
  | t+1 => let r := residue n b t; r*r%n

theorem residue_correct (n b t : ℕ) : residue n b t=b^(2^t)%n := by
  induction t with
  | zero => simp [residue]
  | succ t ih =>
    change (residue n b t*residue n b t)%n=_
    rw [ih,←Nat.mul_mod,pow_succ 2 t,pow_mul,pow_two]

theorem certificate {n b t : ℕ} (lo : 2≤n) (odd : ¬2∣n)
    (bound : n<(2^(t+1)+1)^2) (remainder : b^(2^t)%n=n-1) : n.Prime := by
  have hit : n∣b^(2^t)+1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.add_mod,remainder,Nat.mod_eq_of_lt (by omega : 1<n)]
    have eq : n-1+1=n := by omega
    rw [eq,Nat.mod_self]
  apply Nat.prime_def_le_sqrt.mpr ⟨lo,?_⟩
  intro d d2 ds dn
  let p:=d.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega : d≠1)
  have pd : p∣d := Nat.minFac_dvd d
  have pn:=pd.trans dn
  have other : p≠2 := fun eq => odd (by simpa [eq] using pn)
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt prime other (pn.trans hit)
  have kpos : 0<k := by
    by_contra! zero
    have z:=Nat.eq_zero_of_le_zero zero
    rw [z,zero_mul,zero_add] at hk
    exact prime.ne_one hk
  have hp : 2^(t+1)≤k*2^(t+1) := by
    simpa using Nat.mul_le_mul_right (2^(t+1)) kpos
  have small:=Nat.le_of_dvd (by omega : 0<d) pd
  have low : 2^(t+1)+1≤n.sqrt := by omega
  exact bound.not_ge (Nat.le_sqrt'.mp low)

theorem root19 : Nat.Prime 646730219521 := by
  apply certificate (b:=2) (t:=19) (by decide) (by decide) (by decide)
  rw [←residue_correct]
  decide +kernel

theorem child19 : Nat.Prime 323365109761 := by
  apply certificate (b:=13^308385) (t:=19) (by decide) (by decide) (by decide)
  rw [←residue_correct]
  decide +kernel

theorem grandchild19 : Nat.Prime 161682554881 := by
  apply certificate (b:=17^308385) (t:=18) (by decide) (by decide) (by decide)
  rw [←residue_correct]
  decide +kernel

#print axioms certificate
#print axioms root19
#print axioms child19
#print axioms grandchild19
end FermatProth
