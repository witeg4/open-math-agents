import BinaryCuts

namespace EightMany
open Finset

theorem disjoint_orders {p l m : ℕ} (pr : p.Prime) (p2 : p≠2)
    (dl : p∣65536^l+1) (dm : p∣65536^m+1) (ol : Odd l)
    (cop : l.Coprime m) : p=65537 := by
  letI : Fact p.Prime := ⟨pr⟩
  let x := (65536:ZMod p)
  have neg {v : ℕ} (dv : p∣65536^v+1) : x^v= -1 := by
    have eqn := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at eqn
    exact eq_neg_of_add_eq_zero_left eqn
  have order {v : ℕ} (dv : p∣65536^v+1) : orderOf (x^2)∣v := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [←pow_mul,Nat.mul_comm,pow_mul,neg dv]
    norm_num
  have h := Nat.dvd_gcd (order dl) (order dm)
  rw [cop.gcd_eq_one] at h
  have sq : x^2=1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp h)
  obtain ⟨b,lb⟩ := ol
  have xl := neg dl
  rw [lb,pow_succ,pow_mul,sq,one_pow,one_mul] at xl
  have z : ((65537:ℕ):ZMod p)=0 := by
    rw [show (65537:ℕ)=65536+1 by decide,Nat.cast_add,Nat.cast_one]
    change x+1=0
    rw [xl,neg_add_cancel]
  exact (Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 65537)).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp z)

theorem count {S L : Finset ℕ} (w : 65537∈S)
    (odd : ∀ l∈L,Odd l) (cop : ∀ l∈L,∀ m∈L,l≠m → l.Coprime m)
    (sources : ∀ l∈L,∃ p q : ℕ,p∈S ∧ q∈S ∧ p.Prime ∧ q.Prime ∧
      p≠2 ∧ q≠2 ∧ p≠65537 ∧ q≠65537 ∧ p≠q ∧ p∣65536^l+1 ∧ q∣65536^l+1) :
    1+2*L.card ≤ S.card := by
  classical
  induction L using Finset.induction_on generalizing S with
  | empty => simpa using card_pos.mpr ⟨65537,w⟩
  | @insert l L fresh ih =>
    obtain ⟨p,q,pm,qm,pp,qp,p2,q2,pw,qw,pq,pl,ql⟩ := sources l (mem_insert_self ..)
    let R := (S.erase p).erase q
    have wR : 65537∈R := mem_erase.mpr ⟨qw.symm,mem_erase.mpr ⟨pw.symm,w⟩⟩
    have qmem : q ∈ S.erase p := mem_erase.mpr ⟨pq.symm,qm⟩
    have cr : R.card=S.card-1-1 := by
      simp [R,card_erase_of_mem qmem,card_erase_of_mem pm]
    have bound := ih wR (fun j hj => odd j (mem_insert_of_mem hj))
      (fun j hj k hk => cop j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj => by
        have ji : j∈insert l L := mem_insert_of_mem hj
        have lj : l≠j := by rintro rfl;exact fresh hj
        have C := cop l (mem_insert_self ..) j ji lj
        obtain ⟨u,v,um,vm,up,vp,u2,v2,uw,vw,uv,uj,vj⟩ := sources j ji
        have avoid {t : ℕ} (tm : t∈S) (tj : t∣65536^j+1) : t∈R := by
          apply mem_erase.mpr
          refine ⟨?_,mem_erase.mpr ⟨?_,tm⟩⟩
          · rintro rfl
            exact qw (disjoint_orders qp q2 ql tj (odd l (mem_insert_self ..)) C)
          · rintro rfl
            exact pw (disjoint_orders pp p2 pl tj (odd l (mem_insert_self ..)) C)
        exact ⟨u,v,avoid um uj,avoid vm vj,up,vp,u2,v2,uw,vw,uv,uj,vj⟩)
    rw [card_insert_of_notMem fresh]
    omega
end EightMany
