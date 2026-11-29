import Mathlib
namespace OppermannCube

theorem digits {M A B P S : ℕ} (m : 1<M) (pa : 0<A) (pb : 0<B)
    (size : (M*A+1)*(M*B+1)<M^3) (hs : S<M)
    (eq : (M*A+1)*(M*B+1)=1+M*(M*P+S)) :
    P=A*B ∧ S=A+B := by
  have ab : A+B≤A*B+1 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A≠0)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B≠0)
    nlinarith [Nat.zero_le (a*b)]
  have sum : A+B<M := by
    by_contra! h
    have h1:=Nat.mul_le_mul_left (M*M) (h.trans ab)
    have h2:=Nat.mul_le_mul_left M h
    nlinarith
  have hraw : M*(M*(A*B)+(A+B))+1=M*(M*P+S)+1 := by
    calc
      _=(M*A+1)*(M*B+1) := by ring
      _=_ := by rw [eq];omega
  have hrow : M*(A*B)+(A+B)=M*P+S :=
    Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel hraw)
  have last := congrArg (fun z : ℕ => z%M) hrow
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt sum,Nat.mod_eq_of_lt hs] at last
  have endeq : A+B=S := by simpa [Nat.add_mod,Nat.mod_eq_of_lt sum,Nat.mod_eq_of_lt hs] using last
  rw [endeq] at hrow
  exact ⟨(Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel hrow)).symm,endeq.symm⟩

theorem prime_of_digits {N M P S : ℕ} (n : 1<N) (m : 1<M) (size : N<M^3)
    (enc : N=1+M*(M*P+S)) (hs : S<M)
    (factors : ∀ q : ℕ, q.Prime → q∣N → q%M=1)
    (test : P=0 ∨ ¬∃ d : ℕ, S^2=4*P+d^2) : N.Prime := by
  by_contra no
  let q:=N.minFac
  have pr : q.Prime := Nat.minFac_prime (by omega)
  have d : q∣N := Nat.minFac_dvd N
  have qn : q<N := (Nat.not_prime_iff_minFac_lt (by omega)).mp no
  obtain ⟨r,fac⟩ := d
  have rp : 1<r := by
    by_contra! a
    rcases (show r=0 ∨ r=1 by omega) with e|e
    · rw [e,mul_zero] at fac;omega
    · rw [e,mul_one] at fac;omega
  have q1:=factors q pr ⟨r,fac⟩
  have n1 : N%M=1 := by rw [enc,Nat.add_mod];simp [Nat.mod_eq_of_lt m]
  rw [fac,Nat.mul_mod,q1,one_mul,Nat.mod_mod] at n1
  let A:=q/M
  let B:=r/M
  have qa : q=M*A+1 := by have h:=Nat.div_add_mod q M;rw [q1] at h;exact h.symm
  have rb : r=M*B+1 := by have h:=Nat.div_add_mod r M;rw [n1] at h;exact h.symm
  have ap : 0<A := by by_contra! z;rw [Nat.eq_zero_of_le_zero z,mul_zero,zero_add] at qa;exact pr.ne_one qa
  have bp : 0<B := by by_contra! z;rw [Nat.eq_zero_of_le_zero z,mul_zero,zero_add] at rb;omega
  have full : N=(M*A+1)*(M*B+1) := by calc
    N=q*r := fac
    _=_ := congrArg₂ (·*·) qa rb
  obtain ⟨prod,add⟩ := digits m ap bp (full ▸ size) hs (full.symm.trans enc)
  rcases test with z|disc
  · have := Nat.mul_pos ap bp
    omega
  · apply disc
    rcases le_total A B with le|le
    · obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le le
      exact ⟨k,by rw [prod,add,h]; ring⟩
    · obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le le
      exact ⟨k,by rw [prod,add,h]; ring⟩

end OppermannCube
