import Exterior
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace BinaryQuadratic
open Finset

theorem prime_residue {q a s : ℕ} (pr : q.Prime) (form : q%8=1) (cut : 2^s ∣ a)
    (hit : q∣2^a+1) : q ≡ 1 [MOD 2*2^(s+1)] := by
  let : Fact q.Prime := ⟨pr⟩
  obtain ⟨u,hu⟩ := cut
  have odd : q≠2 := by omega
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff odd).mpr (Or.inl form)
  let x := r^u
  have nz : (2:ZMod q)≠0 := by
    intro z
    have d : q∣2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z)
    exact odd (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left pr.ne_one)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at z
  have rn : r≠0 := by intro h;rw [h,zero_mul] at hr;exact nz hr
  have hx : x^(2^(s+1))=(2:ZMod q)^a := by
    calc
      _ = r^(u*(2^s*2)) := by dsimp [x];rw [pow_succ,←pow_mul]
      _ = (r^2)^a := by rw [←pow_mul,hu];congr 1;ring
      _ = _ := by rw [pow_two,←hr]
  have bad : x^(2^(s+1))≠1 := by
    intro he
    rw [←hx,he] at z
    exact nz (by simpa only [one_add_one_eq_two] using z)
  have neg : x^(2^(s+1)) = -1 := by rw [hx];linear_combination z
  have full : x^(2^((s+1)+1))=1 := by rw [pow_succ 2 (s+1),pow_mul,neg];norm_num
  have ord : orderOf x=2^((s+1)+1) := orderOf_eq_prime_pow bad full
  have d := ZMod.orderOf_dvd_card_sub_one (pow_ne_zero u rn)
  change orderOf x ∣ q-1 at d
  rw [ord,pow_succ,Nat.mul_comm] at d
  exact ((Nat.modEq_iff_dvd' pr.one_le).mpr d).symm

theorem prod_one {T : Finset ℕ} {m : ℕ} (f : ℕ→ℕ) (row : ∀ p∈T,f p ≡ 1 [MOD m]) :
    (∏ p∈T,f p) ≡ 1 [MOD m] := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [prod_empty]
  | @insert p T out ih =>
    rw [prod_insert out]
    simpa only [mul_one] using (row p (mem_insert_self ..)).mul (ih (fun q qm => row q (mem_insert_of_mem qm)))

theorem escaped_residue {n a s : ℕ} (cut : 2^s ∣ a)
    (mod8 : ∀ q∈(2^a+1).primeFactors,q%8=1)
    (val : ∀ q∈(2^a+1).primeFactors,(1+q^n.factorization q).factorization 2=1) :
    let T:=(2^a+1).primeFactors
    let Y:=∏ q∈T,ordCompl[2] (1+q^n.factorization q)
    (∏ p∈Y.primeFactors\T,p^Y.factorization p) ≡ 1 [MOD 2^(s+1)] := by
  let T:=(2^a+1).primeFactors
  let g:=fun q : ℕ => ordCompl[2] (1+q^n.factorization q)
  let Y:=∏ q∈T,g q
  let I:=∏ p∈T,p^Y.factorization p
  let E:=∏ p∈Y.primeFactors\T,p^Y.factorization p
  have form (q : ℕ) (qm : q∈T) : q ≡ 1 [MOD 2*2^(s+1)] :=
    prime_residue (Nat.prime_of_mem_primeFactors qm) (mod8 q qm) cut (Nat.dvd_of_mem_primeFactors qm)
  have row (q : ℕ) (qm : q∈T) : g q ≡ 1 [MOD 2^(s+1)] := by
    have pow := ((form q qm).pow (n.factorization q)).add_left 1
    rw [one_pow] at pow
    have eqn := Nat.ordProj_mul_ordCompl_eq_self (1+q^n.factorization q) 2
    change 2^(1+q^n.factorization q).factorization 2*g q=1+q^n.factorization q at eqn
    rw [val q qm,pow_one] at eqn
    apply Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ)≠0)
    rw [eqn]; exact pow
  have iv : I ≡ 1 [MOD 2^(s+1)] := prod_one _ (fun q qm => by
    simpa only [one_pow] using ((form q qm).of_mul_left 2).pow (Y.factorization q))
  have yv : Y ≡ 1 [MOD 2^(s+1)] := prod_one g row
  have yn : Y≠0 := (Finset.prod_pos (fun q _ => Nat.ordCompl_pos _ (by positivity)) : 0<Y).ne'
  have eqn : Y=I*E := BinaryProduct.split yn T
  have ie : I*E ≡ E [MOD 2^(s+1)] := by simpa using iv.mul (Nat.ModEq.rfl (a:=E) (n:=2^(s+1)))
  exact ie.symm.trans (eqn ▸ yv)


/-- Each distinct binary prime costs at least s+2 powers of two when 2^s divides a. -/
theorem count {a s : ℕ} (cut : 2^s ∣ a)
    (mod8 : ∀ q∈(2^a+1).primeFactors,q%8=1) :
    (s+2)*(2^a+1).primeFactors.card ≤ a := by
  let T:=(2^a+1).primeFactors
  have size (q : ℕ) (qm : q∈T) : 2^(s+2)<q := by
    have pr:=Nat.prime_of_mem_primeFactors qm
    have form:=prime_residue pr (mod8 q qm) cut (Nat.dvd_of_mem_primeFactors qm)
    have dvd := (Nat.modEq_iff_dvd' pr.one_le).mp form.symm
    have cap := Nat.le_of_dvd (by have := pr.one_lt;omega : 0<q-1) dvd
    rw [pow_succ 2 (s+1),Nat.mul_comm];omega
  by_cases ne : T.Nonempty
  · have h : (∏ _∈T,2^(s+2))<∏ q∈T,q :=
      prod_lt_prod_of_nonempty (fun _ _ => by positivity) size ne
    rw [prod_const,←pow_mul] at h
    have cap := Nat.le_of_dvd (Nat.succ_pos ((2:ℕ)^a)) (Nat.prod_primeFactors_dvd (2^a+1))
    change (∏ q∈T,q)≤2^a+1 at cap
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    change 2^((s+2)*T.card)≤2^a
    omega
  · change (s+2)*T.card≤a
    simp [not_nonempty_iff_eq_empty.mp ne]

end BinaryQuadratic

#print axioms BinaryQuadratic.escaped_residue
#print axioms BinaryQuadratic.count
