import Escape
import Cubic

namespace MultiSupplier
open Finset

/-- Every nonempty set of eligible cubic receivers has a primitive successor
outside the set. Two distinct simple suppliers reserve two incoming valuations. -/
theorem cubic_cut {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (nonempty : T.Nonempty) (sub : T⊆n.primeFactors)
    (cube : ∀ q∈T,5≤q ∧ n.factorization q=3)
    (twoRows : ∀ s∈T,∃ p∈sources n s,∃ b∈sources n s,
      p≠b ∧ n.factorization p=1 ∧ n.factorization b=1) :
    ∃ q∈T,∃ s∈n.primeFactors, s∉T ∧ 3 < s ∧ s∣q^3+1 ∧ 6∣s-1 ∧ orderOf (q:ZMod s)=6 := by
  let A := fun q => MultiCubic.cycl (q-1)
  have mulid (q : ℕ) (m : q∈T) : q^3+1=(q+1)*A q := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by have := (cube q m).1; omega)
    change q^3+1=(q+1)*MultiCubic.cycl (q-1)
    rw [hk]
    simp only [Nat.succ_sub_one,MultiCubic.cycl,Nat.succ_eq_add_one]
    ring
  have dv (q : ℕ) (m : q∈T) : A q∣comp n q := by
    change A q ∣ 1+q^n.factorization q
    rw [(cube q m).2,Nat.add_comm,mulid q m]
    exact dvd_mul_left _ _
  have gr (q : ℕ) (m : q∈T) : 3*q < A q := by
    have lo := (cube q m).1
    let v:=q-1
    have qe : q=v+1 := by dsimp [v]; omega
    have big : 4≤v := by omega
    change 3*q < v*v+v+1
    nlinarith [Nat.mul_le_mul_right v big]
  have cap (s : ℕ) (m : s∈T) : ∑ q∈T,(A q).factorization s≤1 := by
    obtain ⟨p,pm,b,bm,ne,pe,be⟩ := twoRows s m
    have lo := (cube s m).1
    have lim := reserved unit (Nat.prime_of_mem_primeFactors (sub m)) (by omega)
      (cube s m).2 ne pm bm T sub
      (fun h => by have := (cube p h).2; omega) (fun h => by have := (cube b h).2; omega)
    refine le_trans (sum_le_sum (g:=fun q => (comp n q).factorization s) ?_) lim
    intro q qm
    exact (Nat.factorization_le_iff_dvd (by have := gr q qm; omega) (by simp [comp])).mpr (dv q qm) s
  obtain ⟨q,qm,s,sp,s3,out,div⟩ := escape_product T nonempty
    (fun _ m => Nat.prime_of_mem_primeFactors (sub m)) A gr
    (fun q _ => MultiCubic.small_mod (q-1) 9 (by decide) (by decide)) cap
  obtain ⟨big,seed,period,ord⟩ := MultiCubic.primitive (cube q qm).1 sp s3 div
  obtain ⟨npos,prod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect unit
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod npos.ne'] at prod
  have cn : s∣comp n q := div.trans (dv q qm)
  have all := cn.trans (dvd_prod_of_mem (comp n) (sub qm))
  change s ∣ (∏ j∈n.primeFactors,(1+j^n.factorization j)) at all
  rw [prod] at all
  have sn : s∣n := (sp.dvd_mul.mp all).resolve_left (fun d => by have := Nat.le_of_dvd (by decide : 0<2) d; omega)
  exact ⟨q,qm,s,Nat.mem_primeFactors.mpr ⟨sp,sn,npos.ne'⟩,out,big,seed,period,ord⟩
#print axioms cubic_cut
end MultiSupplier
