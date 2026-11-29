import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Arithmetic normalization of the fixed-core branch. -/
namespace Fixed243Initial
open Finset

def shift (p : ℕ) := ordCompl[2] (p+1)

theorem odd_prod (S : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[2] (∏ p∈S,f p)=∏ p∈S,ordCompl[2] (f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha,prod_insert ha,Nat.ordCompl_mul,ih]

theorem odd_balance {a : ℕ} {S : Finset ℕ} (ha : 0<a) (pr : ∀ p∈S,p.Prime ∧ p≠2)
    (eqn : (2^a+1)*244*(∏ p∈S,(p+1)) = 2^(a+1)*243*(∏ p∈S,p)) :
    (2^a+1)*61*(∏ p∈S,shift p)=243*(∏ p∈S,p) := by
  have b := congrArg (fun z : ℕ => ordCompl[2] z) eqn
  have seedodd : Odd (2^a+1) := (even_two.pow_of_ne_zero ha.ne').add_odd odd_one
  have s1 : ordCompl[2] (2^a+1)=2^a+1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
      (Or.inr (by obtain ⟨k,hk⟩ := seedodd; omega))
  have s2 : ∀ p∈S,ordCompl[2] p=p := by
    intro p hp
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    exact Or.inr (fun h => (pr p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr p hp).1).mp h).symm)
  simp only [Nat.ordCompl_mul,odd_prod,Nat.ordCompl_self_pow Nat.prime_two,
    show ordCompl[2] 244=61 by decide +kernel,show ordCompl[2] 243=243 by decide +kernel,
    s1,one_mul] at b
  simpa only [shift,prod_congr rfl s2] using b

theorem normalize_R {R k : ℕ} (hk : R=k*17179869184+1) (three : R%3=2) :
    (R-1)%2^34=0 ∧ R=6*((R+1)/6)-1 ∧ shift R=3*((R+1)/6) := by
  have congruence : (R-1)%2^34=0 := by rw [hk]; simp
  have four : R%4=1 := by rw [hk,Nat.add_mod,Nat.mul_mod]; norm_num
  clear hk k
  have hv : R+1=2^1*((R+1)/2) := by omega
  have os : shift R=(R+1)/2 := by
    unfold shift
    calc
      _ = ordCompl[2] (2^1*((R+1)/2)) := congrArg (fun z => ordCompl[2] z) hv
      _ = _ := Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two (by omega)
  exact ⟨congruence,by omega,os.trans (by omega)⟩

theorem structure_R {a R : ℕ} (pr : R.Prime) (big : 2^34+1≤R) (three : R%3=2)
    (layer : 2^33∣a) (div : R∣2^a+1) :
    (R-1)%2^34=0 ∧ R=6*((R+1)/6)-1 ∧ shift R=3*((R+1)/6) := by
  obtain ⟨u,hu⟩ := layer
  have dv : R∣(2^u)^(2^33)+1 := by rwa [←pow_mul,Nat.mul_comm u,←hu]
  have ne : R≠2 := by norm_num at big; omega
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt pr ne dv
  exact normalize_R hk three

#print axioms odd_balance
#print axioms structure_R
end Fixed243Initial
