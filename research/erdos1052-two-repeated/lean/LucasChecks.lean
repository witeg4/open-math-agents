import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace TernaryLucas

def modAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%p
  | n+1, a =>
    let v := modAux p ((n+1)/2) (a*a%p)
    if (n+1)%2=1 then a*v%p else v
termination_by n a => n
decreasing_by omega

theorem modular (p n a : ℕ) : modAux p n a = a^n%p := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    cases n with
    | zero => simp [modAux]
    | succ n =>
      rw [modAux]
      rw [ih ((n+1)/2) (by omega)]
      have block : ((a*a%p)^((n+1)/2))%p = (a^(2*((n+1)/2)))%p := by
        rw [←Nat.pow_mod,←pow_two,←pow_mul]
      rw [block]
      split
      next odd =>
        conv_rhs => rw [show n+1 = 2*((n+1)/2)+1 by omega,pow_succ]
        rw [Nat.mul_mod a,Nat.mod_mod,←Nat.mul_mod,Nat.mul_comm a]
      next even =>
        conv_rhs => rw [show n+1=2*((n+1)/2) by omega]

theorem power_one {n a k : ℕ} (hn : 1<n) :
    (a:ZMod n)^k=1 ↔ modAux n k a=1 := by
  let : NeZero n := ⟨by omega⟩
  rw [modular,←Nat.cast_pow]
  change ((a^k : ℕ):ZMod n)=1 ↔ a^k%n=1
  constructor
  · intro h
    simpa only [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn] using congrArg ZMod.val h
  · intro h
    apply ZMod.val_injective n
    simpa only [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn] using h

theorem member_of_divides {q : ℕ} (qp : q.Prime) (fs : List (ℕ×ℕ))
    (ps : ∀ v∈fs,v.1.Prime) (hd : q∣(fs.map (fun v => v.1^v.2)).prod) :
    ∃ v∈fs,v.1=q := by
  induction fs with
  | nil => exact (qp.not_dvd_one (by simpa using hd)).elim
  | cons u us ih =>
    simp only [List.map_cons,List.prod_cons] at hd
    rcases qp.dvd_mul.mp hd with hu | hs
    · have same := (Nat.prime_dvd_prime_iff_eq qp (ps u (by simp))).mp (qp.dvd_of_dvd_pow hu)
      exact ⟨u,by simp,same.symm⟩
    · obtain ⟨v,hv,hq⟩ := ih (fun w hw => ps w (by simp [hw])) hs
      exact ⟨v,by simp [hv],hq⟩

theorem check {n a : ℕ} (hn : 1<n) (fs : List (ℕ×ℕ))
    (fac : (fs.map (fun v => v.1^v.2)).prod=n-1)
    (ps : ∀ v∈fs,v.1.Prime)
    (one : modAux n (n-1) a=1)
    (others : fs.all (fun v => decide (modAux n ((n-1)/v.1) a≠1))=true) : n.Prime := by
  apply lucas_primality n (a:ZMod n) ((power_one hn).mpr one)
  intro q qp hd
  obtain ⟨v,hv,hq⟩ := member_of_divides qp fs ps (fac ▸ hd)
  intro bad
  have no := of_decide_eq_true ((List.all_eq_true.mp others) v hv)
  exact no (hq ▸ (power_one hn).mp bad)

end TernaryLucas
