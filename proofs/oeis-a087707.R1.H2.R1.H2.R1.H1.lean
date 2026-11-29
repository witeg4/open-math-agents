import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1

namespace CeilingRunProof

theorem shift {x : ℕ} (h : (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) x) (k : ℕ) : (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) ((fun x : ℕ => (5*x+2)/3)^[k] x) := by
  intro j
  simpa only [Function.iterate_add_apply] using h (j+k)

theorem scaled {x c q t : ℕ} (hc : c=1 ∨ c=2) (h : 2*x+c=3^t*q) :
    2*((fun x : ℕ => (5*x+2)/3)^[t] x)+c=5^t*q := by
  induction t generalizing x q with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ] at h
    have m : 2*x+c=3*(3^t*q) := by rw [h];ring
    have hs : 2*(fun x : ℕ => (5*x+2)/3) x+c=5*(3^t*q) := by change 2*((5*x+2)/3)+c=_; rcases hc with h1|h2 <;> omega
    have hs' : 2*(fun x : ℕ => (5*x+2)/3) x+c=3^t*(5*q) := by rw [hs];ring
    rw [Function.iterate_succ_apply,ih hs',pow_succ]
    ring

theorem strip_eq (x c : ℕ) (hc : c=1 ∨ c=2) :
    2*((fun x : ℕ => (5*x+2)/3)^[(fun y : ℕ => padicValNat 3 y) (2*x+c)] x)+c=(fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))) (2*x+c) := by
  apply scaled hc
  exact (Nat.mul_div_cancel' (pow_padicValNat_dvd (p:=3) (n:=2*x+c))).symm

theorem strip_nondvd {y : ℕ} (hy : 0<y) : ¬3∣(fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))) y := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have d : 3^((fun y : ℕ => padicValNat 3 y) y)∣y := pow_padicValNat_dvd
  have no : ¬3∣y/3^((fun y : ℕ => padicValNat 3 y) y) := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p:=3) (by omega : y≠0)
    obtain ⟨q,hq⟩ := h
    refine ⟨q,?_⟩
    calc
      y = 3^((fun y : ℕ => padicValNat 3 y) y)*(y/3^((fun y : ℕ => padicValNat 3 y) y)) := (Nat.mul_div_cancel' d).symm
      _ = _ := by rw [hq,pow_succ];  ring
  exact fun h => (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h |>.elim
    (fun ha => (by decide : ¬3∣5) (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) ha)) no

theorem other_residue {y c : ℕ} (hc : c=1 ∨ c=2) (hn : y%3≠0) (hz : ¬3∣2*y+c) :
    y%3=3-c := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod] at hz
  have cases : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  rcases hc with rfl|rfl <;> rcases cases with e|e|e <;> first | exact e | exact (hn e).elim | norm_num [e] at hz

theorem phase {x c : ℕ} (hc : c=1 ∨ c=2) (h : (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) x) :
    ((fun x : ℕ => (5*x+2)/3)^[(fun y : ℕ => padicValNat 3 y) (2*x+c)] x)%3=3-c := by
  apply other_residue hc (h _)
  rw [strip_eq x c hc]
  exact strip_nondvd (by rcases hc with a|b <;> omega)

theorem two_runs {x : ℕ} (h : (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) x) :
    ∃ z, (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) z ∧ z%3=2 ∧ (fun y : ℕ => let S := (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))); S (S y-1)+1) (2*x+2)=2*z+2 := by
  let a := (fun x : ℕ => (5*x+2)/3)^[(fun y : ℕ => padicValNat 3 y) (2*x+2)] x
  have ha : (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) a := shift h _
  let z := (fun x : ℕ => (5*x+2)/3)^[(fun y : ℕ => padicValNat 3 y) (2*a+1)] a
  have za := strip_eq x 2 (by decide)
  change 2*a+2=(fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))) (2*x+2) at za
  have zb := strip_eq a 1 (by decide)
  change 2*z+1=(fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))) (2*a+1) at zb
  refine ⟨z,shift ha _,phase (c:=1) (by decide) ha,?_⟩
  change (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))) ((fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))) (2*x+2)-1)+1=_
  rw [show (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))) (2*x+2)-1=2*a+1 by omega,←zb]

theorem shadow {x : ℕ} (hx : x%3=2) (h : (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) x) (j : ℕ) :
    ∃ z, (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) z ∧ z%3=2 ∧ ((fun y : ℕ => let S := (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))); S (S y-1)+1)^[j] (2*x+2))=2*z+2 := by
  induction j with
  | zero => exact ⟨x,h,hx,rfl⟩
  | succ j ih =>
    obtain ⟨y,hy,_,eq⟩ := ih
    obtain ⟨z,hz,rz,ez⟩ := two_runs hy
    exact ⟨z,hz,rz,by rw [Function.iterate_succ_apply',eq]; exact ez⟩

theorem shadow_dvd {x : ℕ} (hx : x%3=2) (h : (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) x) (j : ℕ) :
    3∣(fun y : ℕ => let S := (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))); S (S y-1)+1)^[j] (2*x+2) := by
  obtain ⟨z,_,rz,eq⟩ := shadow hx h j
  omega
theorem run_prefix {x c j : ℕ} (hc : c=1 ∨ c=2) (hj : j<(fun y : ℕ => padicValNat 3 y) (2*x+c)) :
    ((fun x : ℕ => (5*x+2)/3)^[j] x)%3=c := by
  have pd : 3^((fun y : ℕ => padicValNat 3 y) (2*x+c))∣2*x+c := pow_padicValNat_dvd
  have low : 3^(j+1)∣2*x+c := (pow_dvd_pow 3 hj).trans pd
  obtain ⟨q,hq⟩ := low
  have sc := scaled (x:=x) (c:=c) (q:=3*q) (t:=j) hc (by rw [hq,pow_succ];ring)
  have dj : 3∣2*((fun x : ℕ => (5*x+2)/3)^[j] x)+c := ⟨5^j*q,by rw [sc];ring⟩
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod] at dj
  rcases hc with a|b <;> omega

theorem trace {x : ℕ} (hx : x%3=2) :
    ∃ L, 0<L ∧ (fun y : ℕ => let S := (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))); S (S y-1)+1) (2*x+2)=2*((fun x : ℕ => (5*x+2)/3)^[L] x)+2 ∧
      (∀ j<L, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) ∧ ((fun x : ℕ => (5*x+2)/3)^[L] x)%3≠1 := by
  let t:=(fun y : ℕ => padicValNat 3 y) (2*x+2)
  let a:=(fun x : ℕ => (5*x+2)/3)^[t] x
  let s:=(fun y : ℕ => padicValNat 3 y) (2*a+1)
  let b:=(fun x : ℕ => (5*x+2)/3)^[s] a
  have tp : 0<t := one_le_padicValNat_of_dvd (p:=3) (by omega) (by omega)
  have eqb : (fun x : ℕ => (5*x+2)/3)^[s+t] x=b := Function.iterate_add_apply _ _ _ _
  have za : 2*a+2=(fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))) (2*x+2) := strip_eq x 2 (by decide)
  have zb : 2*b+1=(fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))) (2*a+1) := strip_eq a 1 (by decide)
  refine ⟨s+t,by omega,?_,?_,?_⟩
  · change (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))) ((fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))) (2*x+2)-1)+1=_
    rw [eqb,show (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))) (2*x+2)-1=2*a+1 by omega,←zb]
  · intro j hj
    by_cases e : j<t
    · have r := run_prefix (c:=2) (by decide) e
      omega
    · have l : j-t<s := by omega
      have r := run_prefix (c:=1) (x:=a) (by decide) l
      rw [show j=(j-t)+t by omega,Function.iterate_add_apply]
      change ((fun x : ℕ => (5*x+2)/3)^[j-t] a)%3≠0
      omega
  · have h:=strip_nondvd (y:=2*a+1) (by omega)
    rw [Nat.dvd_iff_mod_eq_zero,←zb,Nat.add_mod,Nat.mul_mod] at h
    rw [eqb]
    omega

theorem reverse_at (k : ℕ) : ∀ x : ℕ, x%3=2 →
    (∀ r : ℕ, 3∣(fun y : ℕ => let S := (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))); S (S y-1)+1)^[r] (2*x+2)) → ((fun x : ℕ => (5*x+2)/3)^[k] x)%3≠0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx all
    obtain ⟨L,hL,tr,inside,_⟩ := trace hx
    by_cases small : k<L
    · exact inside _ small
    · let y:=(fun x : ℕ => (5*x+2)/3)^[L] x
      have oneD : 3∣2*y+2 := (congrArg (fun z : ℕ => 3∣z) tr).mp (all 1)
      have hy : y%3=2 := by
        change 3∣2*y+2 at oneD
        rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod] at oneD
        omega
      have fut : ∀ r : ℕ, 3∣(fun y : ℕ => let S := (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))); S (S y-1)+1)^[r] (2*y+2) := by
        intro r
        have e := congrArg (fun z : ℕ => (fun y : ℕ => let S := (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))); S (S y-1)+1)^[r] z) tr
        exact (congrArg (fun z : ℕ => 3∣z) e).mp (all (r+1))
      have done := ih (k-L) (by omega) y hy fut
      rw [show k=(k-L)+L by omega,Function.iterate_add_apply]
      exact done

theorem exact_shadow {x : ℕ} (hx : x%3=2) :
    (fun x : ℕ => ∀ j : ℕ, ((fun x : ℕ => (5*x+2)/3)^[j] x)%3≠0) x ↔ ∀ r : ℕ, 3∣(fun y : ℕ => let S := (fun y : ℕ => 5^(padicValNat 3 y)*(y/3^(padicValNat 3 y))); S (S y-1)+1)^[r] (2*x+2) :=
  ⟨fun a r => shadow_dvd hx a r,fun a k => reverse_at k x hx a⟩

end CeilingRunProof

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R1_H2_R1.H1 := fun _ hx => CeilingRunProof.exact_shadow hx
