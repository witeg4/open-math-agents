import Runs
namespace CeilingRuns

theorem run_prefix {x c j : ℕ} (hc : c=1 ∨ c=2) (hj : j<v (2*x+c)) :
    (g^[j] x)%3=c := by
  have pd : 3^(v (2*x+c))∣2*x+c := pow_padicValNat_dvd
  have low : 3^(j+1)∣2*x+c := (pow_dvd_pow 3 hj).trans pd
  obtain ⟨q,hq⟩ := low
  have sc := scaled (x:=x) (c:=c) (q:=3*q) (t:=j) hc (by rw [hq,pow_succ];ring)
  have dj : 3∣2*(g^[j] x)+c := ⟨5^j*q,by rw [sc];ring⟩
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod] at dj
  rcases hc with a|b <;> omega

theorem trace {x : ℕ} (hx : x%3=2) :
    ∃ L, 0<L ∧ turn (2*x+2)=2*(g^[L] x)+2 ∧
      (∀ j<L, (g^[j] x)%3≠0) ∧ (g^[L] x)%3≠1 := by
  let t:=v (2*x+2)
  let a:=g^[t] x
  let s:=v (2*a+1)
  let b:=g^[s] a
  have tp : 0<t := one_le_padicValNat_of_dvd (p:=3) (by omega) (by omega)
  have eqb : g^[s+t] x=b := Function.iterate_add_apply _ _ _ _
  have za : 2*a+2=strip (2*x+2) := strip_eq x 2 (by decide)
  have zb : 2*b+1=strip (2*a+1) := strip_eq a 1 (by decide)
  refine ⟨s+t,by omega,?_,?_,?_⟩
  · unfold turn
    rw [eqb,show strip (2*x+2)-1=2*a+1 by omega,←zb]
  · intro j hj
    by_cases e : j<t
    · have r := run_prefix (c:=2) (by decide) e
      omega
    · have l : j-t<s := by omega
      have r := run_prefix (c:=1) (x:=a) (by decide) l
      rw [show j=(j-t)+t by omega,Function.iterate_add_apply]
      change (g^[j-t] a)%3≠0
      omega
  · have h:=strip_nondvd (y:=2*a+1) (by omega)
    rw [Nat.dvd_iff_mod_eq_zero,←zb,Nat.add_mod,Nat.mul_mod] at h
    rw [eqb]
    omega

theorem reverse_at (k : ℕ) : ∀ x : ℕ, x%3=2 →
    (∀ r : ℕ, 3∣turn^[r] (2*x+2)) → (g^[k] x)%3≠0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx all
    obtain ⟨L,hL,tr,inside,_⟩ := trace hx
    by_cases small : k<L
    · exact inside _ small
    · let y:=g^[L] x
      have oneD := all 1
      simp only [Function.iterate_one] at oneD
      rw [tr] at oneD
      have hy : y%3=2 := by
        change 3∣2*y+2 at oneD
        rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod] at oneD
        omega
      have fut : ∀ r : ℕ, 3∣turn^[r] (2*y+2) := by
        intro r
        have hh:=all (r+1)
        rw [Function.iterate_succ_apply,tr] at hh
        exact hh
      have done := ih (k-L) (by omega) y hy fut
      rw [show k=(k-L)+L by omega,Function.iterate_add_apply]
      exact done

theorem exact_shadow {x : ℕ} (hx : x%3=2) :
    Avoid x ↔ ∀ r : ℕ, 3∣turn^[r] (2*x+2) :=
  ⟨fun a r => shadow_dvd hx a r,fun a k => reverse_at k x hx a⟩

end CeilingRuns
