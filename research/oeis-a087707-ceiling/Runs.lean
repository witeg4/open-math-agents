import Mathlib

namespace CeilingRuns

def g (x : ℕ) : ℕ := (5*x+2)/3
def v (y : ℕ) : ℕ := padicValNat 3 y
def strip (y : ℕ) : ℕ := 5^(v y)*(y/3^(v y))
def turn (y : ℕ) : ℕ := strip (strip y-1)+1
def Avoid (x : ℕ) : Prop := ∀ j : ℕ, (g^[j] x)%3 ≠ 0

theorem shift {x : ℕ} (h : Avoid x) (k : ℕ) : Avoid (g^[k] x) := by
  intro j
  simpa only [Function.iterate_add_apply] using h (j+k)

theorem scaled {x c q t : ℕ} (hc : c=1 ∨ c=2) (h : 2*x+c=3^t*q) :
    2*(g^[t] x)+c=5^t*q := by
  induction t generalizing x q with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ] at h
    have m : 2*x+c=3*(3^t*q) := by rw [h];ring
    have hs : 2*g x+c=5*(3^t*q) := by unfold g; rcases hc with h1|h2 <;> omega
    have hs' : 2*g x+c=3^t*(5*q) := by rw [hs];ring
    rw [Function.iterate_succ_apply,ih hs',pow_succ]
    ring

theorem strip_eq (x c : ℕ) (hc : c=1 ∨ c=2) :
    2*(g^[v (2*x+c)] x)+c=strip (2*x+c) := by
  apply scaled hc
  exact (Nat.mul_div_cancel' (pow_padicValNat_dvd (p:=3) (n:=2*x+c))).symm

theorem strip_nondvd {y : ℕ} (hy : 0<y) : ¬3∣strip y := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have d : 3^(v y)∣y := pow_padicValNat_dvd
  have no : ¬3∣y/3^(v y) := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p:=3) (by omega : y≠0)
    obtain ⟨q,hq⟩ := h
    refine ⟨q,?_⟩
    calc
      y = 3^(v y)*(y/3^(v y)) := (Nat.mul_div_cancel' d).symm
      _ = _ := by rw [hq,pow_succ]; unfold v; ring
  exact fun h => (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h |>.elim
    (fun ha => (by decide : ¬3∣5) (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) ha)) no

theorem other_residue {y c : ℕ} (hc : c=1 ∨ c=2) (hn : y%3≠0) (hz : ¬3∣2*y+c) :
    y%3=3-c := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod] at hz
  have cases : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  rcases hc with rfl|rfl <;> rcases cases with e|e|e <;> first | exact e | exact (hn e).elim | norm_num [e] at hz

theorem phase {x c : ℕ} (hc : c=1 ∨ c=2) (h : Avoid x) :
    (g^[v (2*x+c)] x)%3=3-c := by
  apply other_residue hc (h _)
  rw [strip_eq x c hc]
  exact strip_nondvd (by rcases hc with a|b <;> omega)

theorem two_runs {x : ℕ} (h : Avoid x) :
    ∃ z, Avoid z ∧ z%3=2 ∧ turn (2*x+2)=2*z+2 := by
  let a := g^[v (2*x+2)] x
  have ha : Avoid a := shift h _
  let z := g^[v (2*a+1)] a
  have za := strip_eq x 2 (by decide)
  change 2*a+2=strip (2*x+2) at za
  have zb := strip_eq a 1 (by decide)
  change 2*z+1=strip (2*a+1) at zb
  refine ⟨z,shift ha _,phase (c:=1) (by decide) ha,?_⟩
  unfold turn
  rw [show strip (2*x+2)-1=2*a+1 by omega,←zb]

theorem shadow {x : ℕ} (hx : x%3=2) (h : Avoid x) (j : ℕ) :
    ∃ z, Avoid z ∧ z%3=2 ∧ (turn^[j] (2*x+2))=2*z+2 := by
  induction j with
  | zero => exact ⟨x,h,hx,rfl⟩
  | succ j ih =>
    obtain ⟨y,hy,_,eq⟩ := ih
    obtain ⟨z,hz,rz,ez⟩ := two_runs hy
    exact ⟨z,hz,rz,by rw [Function.iterate_succ_apply',eq,ez]⟩

theorem shadow_dvd {x : ℕ} (hx : x%3=2) (h : Avoid x) (j : ℕ) :
    3∣turn^[j] (2*x+2) := by
  obtain ⟨z,_,rz,eq⟩ := shadow hx h j
  omega
end CeilingRuns
