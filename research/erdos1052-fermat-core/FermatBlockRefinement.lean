import FermatFreshRoots
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.List.Forall2

namespace FermatBlockRefinement
open FermatFreshRoots

/-- Refine an arithmetic progression by multiplying its exponent by 1+2D*z.
The index z itself ranges over an entire arithmetic progression. -/
theorem multipliers {x D Y k : ℕ} (large : 1<x) (even : 2∣x) (dp : 0<D) :
    ∃ q A T : ℕ, q.Prime ∧ Y<q ∧ 0<T ∧ ∀ i : ℕ,
      q^(k+1)∣x^(1+2*D*(A+T*i))+1 := by
  obtain ⟨s,sl,ps⟩ := Nat.exists_infinite_primes (max (x+2) (max (2*D+1) (Y+1)))
  have big : x+1<s := by omega
  obtain ⟨q,pq,sq,hit⟩ := fresh large even ps big
  let T := s*q^k
  have tp : 0<T := Nat.mul_pos ps.pos (pow_pos pq.pos k)
  have cs : Nat.Coprime (2*D) s := (Nat.coprime_of_lt_prime (by positivity) (by omega) ps).symm
  have cq : Nat.Coprime (2*D) q := (Nat.coprime_of_lt_prime (by positivity) (by omega) pq).symm
  have cop : Nat.Coprime (2*D) T := Nat.coprime_mul_iff_right.mpr ⟨cs,cq.pow_right _⟩
  obtain ⟨v,vD,vT⟩ := Nat.chineseRemainder cop 1 0
  have vz : v≠0 := by
    intro z
    change v%(2*D)=1%(2*D) at vD
    rw [z,Nat.zero_mod,Nat.mod_eq_of_lt (by omega)] at vD
    omega
  obtain ⟨A,base⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1≤v)).mp vD.symm
  have vd := Nat.modEq_zero_iff_dvd.mp vT
  have oq : Odd q := pq.odd_of_ne_two (by omega)
  have lifted := lift_root (k:=k) pq oq hit
  refine ⟨q,A,T,pq,by omega,tp,?_⟩
  intro i
  let h := 1+2*D*(A+T*i)
  have he : h=v+T*(2*D*i) := by dsimp [h]; rw [base]; ring
  have divides : T∣h := he ▸ dvd_add vd (dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := divides
  have oh : Odd h := ⟨D*(A+T*i),by dsimp [h]; ring⟩
  have oz : Odd z := (Nat.odd_mul.mp (hz ▸ oh)).2
  change q^(k+1)∣x^h+1
  rw [hz,show T=s*q^k from rfl,pow_mul,pow_mul]
  exact lifted.trans (by simpa only [one_pow] using oz.nat_add_dvd_pow_add_pow ((x^s)^(q^k)) 1)

/-- Each offset can acquire a fresh prescribed prime power while all previously
secured congruences on start values persist on the refined progression. -/
theorem step {B D j Y k : ℕ} (dp : 0<D) (u : 0<B+j) :
    ∃ q C P : ℕ, q.Prime ∧ Y<q ∧ 0<P ∧ ∀ i : ℕ,
      q^(k+1)∣2^(B+j+D*(C+P*i))+1 := by
  obtain ⟨q,A,T,pr,big,pos,all⟩ := multipliers (x:=2^(B+j)) (D:=D) (Y:=Y) (k:=k)
    (one_lt_pow₀ (by decide) u.ne') (dvd_pow_self _ u.ne') dp
  refine ⟨q,2*(B+j)*A,2*(B+j)*T,pr,big,by positivity,?_⟩
  intro i
  have eq : B+j+D*(2*(B+j)*A+2*(B+j)*T*i)=(B+j)*(1+2*D*(A+T*i)) := by ring
  rw [eq,pow_mul]
  exact all i

private theorem member_le_sum {q : ℕ} {xs : List ℕ} (mem : q∈xs) : q≤xs.sum := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with eq|tail
    · omega
    · have := ih tail; omega

/-- Repeating each requested offset k times assigns k different large primes
to that exponent. All primes assigned by the list are distinct across offsets. -/
theorem block (offsets : List ℕ) {B D : ℕ} (bp : 0<B) (dp : 0<D) (Y k : ℕ) :
    ∃ C P : ℕ, ∃ qs : List ℕ, 0<P ∧ qs.Nodup ∧
      List.Forall₂ (fun j q => q.Prime ∧ Y<q ∧ ∀ i : ℕ,
        q^(k+1)∣2^(B+j+D*(C+P*i))+1) offsets qs := by
  induction offsets with
  | nil => exact ⟨0,1,[],by decide,List.nodup_nil,List.Forall₂.nil⟩
  | cons j js ih =>
    obtain ⟨C,P,qs,hP,uniq,old⟩ := ih
    obtain ⟨q,U,V,prime,big,hV,found⟩ := step (B:=B+D*C) (D:=D*P) (j:=j)
      (Y:=Y+qs.sum) (k:=k) (Nat.mul_pos dp hP) (by omega)
    refine ⟨C+P*U,P*V,q::qs,Nat.mul_pos hP hV,List.nodup_cons.mpr ⟨?_,uniq⟩,?_⟩
    · intro h
      have := member_le_sum h
      omega
    · apply List.Forall₂.cons
      · refine ⟨prime,by omega,?_⟩
        intro i
        rw [show B+j+D*(C+P*U+P*V*i)=(B+D*C)+j+D*P*(U+V*i) by ring]
        exact found i
      · apply List.Forall₂.imp _ old
        rintro j' q' ⟨pr,lower,h⟩
        refine ⟨pr,lower,?_⟩
        intro i
        rw [show B+j'+D*(C+P*U+P*V*i)=B+j'+D*(C+P*(U+V*i)) by ring]
        exact h _

#print axioms block

#print axioms step
end FermatBlockRefinement
