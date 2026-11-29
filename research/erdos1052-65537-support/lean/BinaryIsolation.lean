import Paired
import Mathlib.NumberTheory.Multiplicity

namespace EightBinary

theorem large_factor {q : ℕ} (pr : q.Prime) (q2 : q≠2) (qw : q≠65537)
    (qd : q∣65536^65537+1) : 94465<q := by
  letI : Fact q.Prime := ⟨pr⟩
  let x := (65536:ZMod q)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr qd
  push_cast at z
  have xp : x^65537 = -1 := eq_neg_of_add_eq_zero_left z
  have nz : x≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at xp
    exact one_ne_zero (neg_eq_zero.mp xp.symm)
  have o := ZMod.orderOf_dvd_card_sub_one nz
  have d : orderOf x ∣ 65537*2 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul,xp];norm_num)
  have wp : Nat.Prime 65537 := by norm_num
  by_contra! small
  have nq : ¬65537∣q-1 := by
    intro dv
    have gt := pr.two_le
    have eqn : q=65538 := by omega
    subst q
    norm_num at pr
  have cop := (wp.coprime_iff_not_dvd.mpr (fun a => nq (a.trans o))).symm
  have two : x^2=1 := orderOf_dvd_iff_pow_eq_one.mp (cop.dvd_of_dvd_mul_left d)
  rw [show (65537:ℕ)=2*32768+1 by decide,pow_succ,pow_mul,two,one_pow,one_mul] at xp
  have ht : ((65537:ℕ):ZMod q)=0 := by
    rw [show (65537:ℕ)=65536+1 by decide,Nat.cast_add,Nat.cast_one]
    change x+1=0
    rw [xp,neg_add_cancel]
  have eqn := (Nat.prime_dvd_prime_iff_eq pr wp).mp ((ZMod.natCast_eq_zero_iff _ _).mp ht)
  exact qw eqn

theorem forced_large : ∃ q : ℕ,q.Prime ∧ q%3=2 ∧ 94465<q ∧ q∣65536^65537+1 := by
  let X := 65536^65537+1
  let N := X/65537^2
  have r : N%3=2 := by decide +kernel
  obtain ⟨q,qp,qd,qr⟩ := EightPair.residue_prime r
  have dd : 65537^2∣X := by decide +kernel
  have full : q∣X := qd.trans (Nat.div_dvd_of_dvd dd)
  have q2 : q≠2 := by rintro rfl;exact (by decide +kernel : ¬2∣X) full
  have qw : q≠65537 := by rintro rfl;exact (by decide +kernel : ¬65537∣N) qd
  exact ⟨q,qp,qr,large_factor qp q2 qw full,full⟩

theorem binary {a : ℕ} (ha : a%32=16)
    (none : ∀ q : ℕ,q.Prime → q%3=2 → 94465<q → ¬q∣2^a+1) :
    ¬65537∣a ∧ (2^a+1).factorization 65537=1 := by
  let u := a/16
  have eqn : a=16*u := by dsimp [u]; omega
  have odd : Odd u := by rw [Nat.odd_iff];dsimp [u];omega
  have wp : Nat.Prime 65537 := by norm_num
  have nu : ¬65537∣u := by
    rintro ⟨v,ev⟩
    have vo : Odd v := by
      rw [Nat.odd_iff] at odd ⊢
      rw [ev,Nat.mul_mod] at odd
      simpa using odd
    have edge := vo.nat_add_dvd_pow_add_pow ((65536:ℕ)^65537) 1
    rw [one_pow,←pow_mul,←ev] at edge
    obtain ⟨q,qp,qr,qb,qd⟩ := forced_large
    have dst := qd.trans edge
    apply none q qp qr qb
    rw [eqn,pow_mul]
    exact dst
  have na : ¬65537∣a := by rw [eqn]; exact fun h => ((wp.dvd_mul.mp h).elim (by decide : ¬65537∣16) nu)
  letI : Fact (Nat.Prime 65537) := ⟨wp⟩
  have h := padicValNat.pow_add_pow (p:=65537) (x:=65536) (y:=1) (by decide) (by decide) (by decide) odd
  have uf := Nat.factorization_eq_zero_of_not_dvd nu
  refine ⟨na,?_⟩
  rw [eqn,pow_mul]
  change (65536^u+1).factorization 65537=1
  simpa only [Nat.factorization_def _ wp,one_pow,show 65536+1=65537 by decide,
    padicValNat.self (by decide : 1 < 65537),show padicValNat 65537 u=0 from (Nat.factorization_def _ wp ▸ uf),add_zero] using h
end EightBinary
