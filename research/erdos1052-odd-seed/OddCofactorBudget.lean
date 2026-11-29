import OddLayerCharge
import Mathlib.Data.Nat.MaxPowDiv

namespace OddLayerCharge
open Finset

def remainder (n : ℕ) : ℕ :=
  n/(2^(padicValNat 2 n)*(2^(padicValNat 2 n)+1))

def larger (n l : ℕ) : Finset ℕ :=
  (remainder n).primeFactors.filter (fun q => l<q ∧ q%3=2)

private theorem split {n : ℕ} (hp : OddThreeBudget.Balanced n) (odd : Odd (padicValNat 2 n)) :
    ∃ c, n=2^(padicValNat 2 n)*(2^(padicValNat 2 n)+1)*c ∧ 0<c ∧ remainder n=c := by
  let b:=2^(padicValNat 2 n)
  have bpos : 0<b := pow_pos (by decide) _
  have div : b∣n:=pow_padicValNat_dvd
  have cop : Nat.Coprime b (b+1):=by simp
  obtain ⟨c,h⟩:=cop.mul_dvd_of_dvd_of_dvd div (OddThreeBudget.seed_divides hp odd)
  refine ⟨c,h,?_,?_⟩
  · by_contra! z
    have cz : c=0 := by omega
    rw [cz,mul_zero] at h
    exact hp.2.ne' h
  · change n/(b*(b+1))=c
    rw [h,Nat.mul_div_cancel_left _ (Nat.mul_pos bpos (by omega))]

private theorem outside {n q : ℕ} (hp : OddThreeBudget.Balanced n)
    (odd : Odd (padicValNat 2 n)) (qp : q.Prime) (q2 : q≠2)
    (div : q ∣ n/(2^(padicValNat 2 n)+1)) : q ∈ (remainder n).primeFactors := by
  let b:=2^(padicValNat 2 n)
  obtain ⟨c,h,cp,eq⟩:=split hp odd
  change n=b*(b+1)*c at h
  change q∣n/(b+1) at div
  rw [h,show b*(b+1)*c=(b+1)*(b*c) by ring,Nat.mul_div_cancel_left _ (Nat.succ_pos b)] at div
  have nb : ¬q∣b := fun dv => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow dv))
  rw [eq]
  exact Nat.mem_primeFactors.mpr ⟨qp,(qp.dvd_mul.mp div).resolve_left nb,cp.ne'⟩

private theorem order_lt {p d : ℕ} (prime : p.Prime) (dn : d≠0) (ord : orderOf (-2 : ZMod p)=d) : d<p := by
  let : Fact p.Prime:=⟨prime⟩
  have nz : (-2 : ZMod p)≠0 := by
    intro z
    have h:=pow_orderOf_eq_one (-2 : ZMod p)
    rw [ord,z,zero_pow dn] at h
    exact zero_ne_one h
  have dvd:=ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at dvd
  have:=Nat.le_of_dvd (by have:=prime.two_le; omega) dvd
  omega

/-- Every occurrence of the largest residue-two prime in the binary exponent
requires either a factor of three or a larger residue-two prime in the odd cofactor. -/
theorem largest_budget {n l e : ℕ} (hp : OddThreeBudget.Balanced n)
    (odd : Odd (padicValNat 2 n)) (prime : l.Prime) (ol : Odd l) (rl : l%3=2)
    (div : l^e ∣ padicValNat 2 n)
    (maximal : ∀ q, q.Prime → q%3=2 → q∣padicValNat 2 n → q≤l) :
    1+padicValNat 3 (padicValNat 2 n)+e ≤ n.factorization 3+(larger n l).card := by
  classical
  let T:=OddThreeBudget.contributing n ∪ larger n l
  have cover : (Finset.univ : Finset (Fin e)).image (fun i => l^(i.val+1)) ⊆
      T.image (fun q : ℕ => orderOf (-2 : ZMod q)) := by
    intro d dh
    obtain ⟨i,_,rfl⟩:=mem_image.mp dh
    obtain ⟨q,qp,rq,ord,hit⟩:=alternatives hp odd prime ol rl ((pow_dvd_pow l i.isLt).trans div)
    have lt:=order_lt qp (pow_ne_zero _ prime.ne_zero) ord
    have lp : l≤l^(i.val+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    have lq : l<q := by omega
    have qa : ¬q∣padicValNat 2 n := fun v => (Nat.not_le_of_lt lq) (maximal q qp rq v)
    refine mem_image.mpr ⟨q,?_,ord⟩
    rcases hit.resolve_left qa with hv|hv
    · exact mem_union_left _ hv
    · have q2 : q≠2 := by have:=prime.two_le; omega
      exact mem_union_right _ (mem_filter.mpr ⟨outside hp odd qp q2 hv,lq,rq⟩)
  have inj : Function.Injective (fun i : Fin e => l^(i.val+1)) := by
    intro i j h
    exact Fin.ext (Nat.succ_inj.mp (Nat.pow_right_injective prime.two_le h))
  have cnt:= (Finset.card_le_card cover).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at cnt
  have union := Finset.card_union_le (OddThreeBudget.contributing n) (larger n l)
  change e ≤ (OddThreeBudget.contributing n ∪ larger n l).card at cnt
  have base:=OddThreeBudget.card_budget hp odd
  omega
#print axioms largest_budget
noncomputable def layersAbove (a z : ℕ) : Finset ℕ := by
  classical
  exact a.divisors.filter (fun d => z≤d ∧ ∃ l k : ℕ, l.Prime ∧ Odd l ∧ l%3=2 ∧ d=l^(k+1))

def exponentPrimesAbove (a z : ℕ) : Finset ℕ :=
  a.primeFactors.filter (fun q => z<q ∧ q%3=2)

/-- At every threshold, distinct large orders must find distinct primes.
A witness can absorb its odd valuation in the exponent, at three, or in the
odd cofactor. Every witness in the first or third group exceeds the threshold. -/
theorem threshold_budget {n : ℕ} (hp : OddThreeBudget.Balanced n)
    (odd : Odd (padicValNat 2 n)) (z : ℕ) :
    1+padicValNat 3 (padicValNat 2 n)+(layersAbove (padicValNat 2 n) z).card ≤
      n.factorization 3+(exponentPrimesAbove (padicValNat 2 n) z).card+(larger n z).card := by
  classical
  let a:=padicValNat 2 n
  let P:=exponentPrimesAbove a z
  let Q:=larger n z
  let T:=OddThreeBudget.contributing n ∪ (P ∪ Q)
  have cover : layersAbove a z ⊆ T.image (fun q : ℕ => orderOf (-2 : ZMod q)) := by
    intro d h
    obtain ⟨dv,zd,l,k,lp,ol,rl,eq⟩:=mem_filter.mp h
    obtain ⟨q,qp,rq,ord,hit⟩:=alternatives hp odd lp ol rl
      (show l^(k+1)∣a by rw [←eq]; exact (Nat.mem_divisors.mp dv).1)
    have lt:=order_lt qp (pow_ne_zero _ lp.ne_zero) ord
    have zq : z<q := by omega
    have ll : l≤l^(k+1) := by simpa using (Nat.pow_le_pow_right lp.pos (show 1≤k+1 by omega))
    have q2 : q≠2 := by have:=lp.two_le; omega
    refine mem_image.mpr ⟨q,?_,ord.trans eq.symm⟩
    rcases hit with qa|hc|rem
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨qp,qa,odd.pos.ne'⟩,zq,rq⟩))
    · exact mem_union_left _ hc
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
        ⟨outside hp odd qp q2 rem,zq,rq⟩))
  have bound:=(Finset.card_le_card cover).trans Finset.card_image_le
  have u:=Finset.card_union_le (OddThreeBudget.contributing n) (P ∪ Q)
  have v:=Finset.card_union_le P Q
  have budget:=OddThreeBudget.card_budget hp odd
  change (layersAbove a z).card≤(OddThreeBudget.contributing n ∪ (P ∪ Q)).card at bound
  change 1+padicValNat 3 a+(layersAbove a z).card≤n.factorization 3+P.card+Q.card
  change 1+padicValNat 3 a+(OddThreeBudget.contributing n).card ≤ n.factorization 3 at budget
  omega
#print axioms threshold_budget

end OddLayerCharge
