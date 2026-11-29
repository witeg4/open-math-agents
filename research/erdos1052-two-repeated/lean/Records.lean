import Ledger
import Mathlib.NumberTheory.Fermat

namespace TwoCoreRecords
open Finset TwoCoreLedger

def ordinary (w q : ℕ) : Bool :=
  decide (q≠w ∧ (q<54525953 ∨ q%3≠2 ∨ (q-1)%2^21≠0))

theorem ordinary_ne {n w z q : ℕ} (m : Model n w z) (res : z%3=2) (period : 2^21∣z-1)
    (ok : ordinary w q=true) : q≠w ∧ q≠z := by
  obtain ⟨qw,h⟩ := of_decide_eq_true ok
  refine ⟨qw,?_⟩
  rintro rfl
  rcases h with low|bad|bad
  · have := m.zlo; omega
  · exact bad res
  · exact bad (Nat.mod_eq_zero_of_dvd period)

theorem fermat_period {n w z t : ℕ} (m : Model n w z) (big : 20≤t) (dvd : z∣Nat.fermatNumber t) :
    2^21∣z-1 := by
  have zp := ((m.repeated z).mpr (Or.inr rfl)).1
  obtain ⟨v,hv⟩ := Nat.fermat_primeFactors_one_lt t z (by omega) zp dvd
  have ds : 2^21∣2^(t+2) := pow_dvd_pow 2 (by omega)
  have eqn : z-1=v*2^(t+2) := by omega
  rw [eqn]
  exact ds.trans (dvd_mul_left _ _)

def donor (p : ℕ) : List ℕ → ℕ
  | [] => p
  | q::qs => donor q qs

def follows (P : ℕ → Bool) (w target : ℕ) : ℕ → List ℕ → Bool
  | x,[] => decide (x%target=0)
  | x,q::qs => P q && decide (2100≤q) && ordinary w q && decide (x%q=0) &&
      follows P w target (q+1) qs

theorem source {n w z : ℕ} (m : Model n w z) (res : z%3=2) (period : 2^21∣z-1)
    {P : ℕ → Bool} (sound : ∀ p,P p=true → p.Prime) {q : ℕ}
    (path : List ℕ) {p x : ℕ} (pm : p∈n.primeFactors) (large : 2100≤p)
    (xd : x∣component n p) (ok : follows P w q x path=true) :
    donor p path∈n.primeFactors ∧ 2100≤donor p path ∧ q∣component n (donor p path) := by
  induction path generalizing p x with
  | nil => exact ⟨pm,large,(Nat.dvd_of_mod_eq_zero (of_decide_eq_true ok)).trans xd⟩
  | cons r rs ih =>
    simp only [follows,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨pp,lo⟩,role⟩,div⟩,rest⟩ := ok
    have pr := sound r pp
    have ⟨rw',rz⟩ := ordinary_ne m res period role
    have rm := odd_enters m pr (by omega) (((Nat.dvd_of_mod_eq_zero div).trans xd).trans (component_dvd m pm))
    have eqn := successor m pr (by omega) rw' rz rm
    exact ih rm lo (by rw [eqn]) rest

theorem wseed {n w z j : ℕ} (m : Model n w z) (hit : ∃ k,n.factorization w=j*(2*k+1)) :
    w∈n.primeFactors ∧ w^j+1∣component n w := by
  obtain ⟨k,he⟩ := hit
  have ⟨pr,_,sq⟩ := (m.repeated w).mpr (Or.inl rfl)
  have wm := support m pr ((dvd_pow_self w (by decide : 2≠0)).trans sq)
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  exact ⟨wm,by simpa only [component,he,pow_mul,one_pow,Nat.add_comm] using
    odd.nat_add_dvd_pow_add_pow (x:=w^j) (y:=1)⟩

inductive Record where
  | forbidden (q : ℕ) (path : List ℕ)
  | square (q : ℕ) (path : List ℕ)
  | shared (q : ℕ) (first second : List ℕ)
  | known (q : ℕ) (path : List ℕ)
  | twoRoots (q r : ℕ)
deriving Inhabited

def verifies (P : ℕ → Bool) (w j : ℕ) : Record → Bool
  | .forbidden q ps => P q && decide (2<q ∧ q<2100 ∧ q∉([3,5,7,19,31,223,607] : List ℕ)) &&
      follows P w q (w^j+1) ps
  | .square q ps => P q && decide (2<q) && ordinary w q && follows P w (q^2) (w^j+1) ps
  | .shared q ps ts => P q && decide (2<q) && ordinary w q && decide (donor w ps≠donor w ts) &&
      follows P w q (w^j+1) ps && follows P w q (w^j+1) ts
  | .known q ps => decide (q∈([3,5,7,19] : List ℕ)) && follows P w q (w^j+1) ps
  | .twoRoots q r => P q && P r && decide (w<q ∧ w<r ∧ q%3=2 ∧ r%3=2 ∧ q≠r ∧
      (w^j+1)%q=0 ∧ (w^j+1)%r=0)

theorem rejects {n w z j : ℕ} (m : Model n w z) (res : z%3=2) (period : 2^21∣z-1)
    (hit : ∃ k,n.factorization w=j*(2*k+1)) {P : ℕ→Bool} (sound : ∀ p,P p=true → p.Prime)
    {c : Record} (ok : verifies P w j c=true) : False := by
  obtain ⟨wm,wd⟩ := wseed m hit
  have follow {q : ℕ} {p : List ℕ} (h : follows P w q (w^j+1) p=true) :=
    source m res period sound p wm m.wlo wd h
  cases c with
  | forbidden q ps =>
    simp only [verifies,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨qp,lo,hi,out⟩,h⟩ := ok
    obtain ⟨pm,_,d⟩ := follow h
    have mem := odd_enters m (sound _ qp) (by omega) (d.trans (component_dvd m pm))
    have opts := m.below q (sound _ qp) (Nat.dvd_of_mem_primeFactors mem) hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases opts with eq | rest
    · omega
    · exact out rest
  | square q ps =>
    simp only [verifies,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨qp,lo⟩,role⟩,h⟩ := ok
    obtain ⟨pm,_,d⟩ := follow h
    obtain ⟨qw,qz⟩ := ordinary_ne m res period role
    exact no_square m (sound _ qp) (by omega) qw qz (d.trans (component_dvd m pm))
  | shared q ps ts =>
    simp only [verifies,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨qp,lo⟩,role⟩,ne⟩,h⟩,k⟩ := ok
    obtain ⟨pm,_,pd⟩ := follow h
    obtain ⟨tm,_,td⟩ := follow k
    obtain ⟨qw,qz⟩ := ordinary_ne m res period role
    exact collision m pm tm ne (sound _ qp) (by omega) qw qz pd td
  | known q ps =>
    simp only [verifies,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨pm,large,d⟩ := follow ok.2
    exact saturated m large pm ok.1 d
  | twoRoots q r =>
    simp only [verifies,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨pq,pr⟩,lq,lr,rq,rr,ne,dq,dr⟩ := ok
    have equals {p : ℕ} (pr : p.Prime) (lo : w<p) (mod3 : p%3=2) (dv : (w^j+1)%p=0) : p=z := by
      by_contra miss
      have wlo := m.wlo
      have pm := odd_enters m pr (by omega) (((Nat.dvd_of_mod_eq_zero dv).trans wd).trans (component_dvd m wm))
      have eqn := successor m pr (by omega) (by omega) miss pm
      exact saturated m (by omega) pm (by decide : 3∈([3,5,7,19] : List ℕ)) (eqn ▸ (by omega : 3∣p+1))
    exact ne ((equals (sound _ pq) lq rq dq).trans (equals (sound _ pr) lr rr dr).symm)

#print axioms rejects
end TwoCoreRecords
