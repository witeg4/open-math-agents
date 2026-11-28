import UnitaryBalance
import Mathlib.Tactic

/-! Forced prime-power sources when the unique repeated odd prime is 3
and its exponent is 11. -/
set_option maxRecDepth 8000

namespace UnitaryEleven
open Finset UnitaryBalance

abbrev OnlyThree (n : ℕ) := ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=3

private lemma simple {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (only : OnlyThree n)
    (pm : p∈n.primeFactors) (p2 : p≠2) (p3 : p≠3) : n.factorization p=1 := by
  have hp := Nat.prime_of_mem_primeFactors pm
  have pos := hp.factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  by_contra ne
  have big : 2≤n.factorization p := by omega
  rw [Nat.factorization_def _ hp] at big
  let _ : Fact p.Prime := ⟨hp⟩
  exact p3 ((only p).mp ⟨hp,p2,(padicValNat_dvd_iff_le perfect.2.ne').mpr big⟩)

private lemma target_mem {n p r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (r2 : r≠2) (h : p∈sources n r) : r∈n.primeFactors := by
  obtain ⟨pm,contrib⟩ := mem_filter.mp h
  have succdiv : 1+p^n.factorization p ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect]
    exact dvd_prod_of_mem _ pm
  have not2 : ¬r∣2 := fun d ↦ r2 (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left hr.ne_one)
  rw [Nat.add_comm] at succdiv
  exact Nat.mem_primeFactors.mpr ⟨hr,(hr.coprime_iff_not_dvd.mpr not2).dvd_of_dvd_mul_left
    (contrib.trans succdiv),perfect.2.ne'⟩

private lemma only_source {n p v r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : OnlyThree n) (hr : r.Prime) (r2 : r≠2) (r3 : r≠3)
    (hp : p∈sources n r) (hv : v∈sources n r) : p=v := by
  have bound := source_budget perfect hr (hr.odd_of_ne_two r2)
  rw [simple perfect only (target_mem perfect hr r2 hp) r2 r3] at bound
  have count : (sources n r).card≤1 := by
    calc
      _ = ∑ _p ∈ sources n r, 1 := by simp
      _ ≤ ∑ p ∈ sources n r, (1+padicValNat r (n.factorization p)) :=
        sum_le_sum fun _ _ ↦ by omega
      _ ≤ _ := bound
  exact card_le_one_iff.mp count hp hv

def forced : Finset ℕ := {67,661,17,331,83,7}

private lemma occupied {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (only : OnlyThree n)
    (e : n.factorization 3=11) {r : ℕ} (hr : r∈forced) :
    ∃ v : ℕ, v≤661 ∧ v∈sources n r := by
  have base : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,
    dvd_trans (by norm_num : 3∣3^2) ((only 3).mpr rfl).2.2,perfect.2.ne'⟩
  have first {q : ℕ} (div : q∣3^11+1) : 3∈sources n q := mem_filter.mpr ⟨base,by rwa [e]⟩
  have next {p q r : ℕ} (hp : p.Prime) (p2 : p≠2) (p3 : p≠3) (prev : q∈sources n p)
      (div : r∣p+1) : p∈sources n r := by
    have pm := target_mem perfect hp p2 prev
    exact mem_filter.mpr ⟨pm,by rwa [simple perfect only pm p2 p3,pow_one]⟩
  have a := first (q:=67) (by decide)
  have b := first (q:=661) (by decide)
  have c := next (q:=3) (r:=17) (by decide) (by decide) (by decide) a (by decide)
  have d := next (q:=3) (r:=331) (by decide) (by decide) (by decide) b (by decide)
  have f := next (r:=83) (by decide) (by decide) (by decide) d (by decide)
  have g := next (r:=7) (by decide) (by decide) (by decide) f (by decide)
  simp only [forced,mem_insert,mem_singleton] at hr
  rcases hr with h|h|h|h|h|h <;> subst r
  · exact ⟨3,by decide,a⟩
  · exact ⟨3,by decide,b⟩
  · exact ⟨67,by decide,c⟩
  · exact ⟨661,by decide,d⟩
  · exact ⟨331,by decide,f⟩
  · exact ⟨83,by decide,g⟩

/-- A large prime divisor of the dyadic seed cannot point to any of the
six already supplied simple primes. -/
theorem forbid {n d p r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (only : OnlyThree n)
    (e : n.factorization 3=11) (odd : Odd (padicValNat 2 n)) (big : 661<p)
    (prime : p.Prime) (seed : p∣2^d+1) (target : r∈forced) (edge : r∣p+1) :
    ¬d∣padicValNat 2 n := by
  rintro ⟨v,eq⟩
  have mult : Odd v := (Nat.odd_mul.mp (eq ▸ odd : Odd (d*v))).2
  have hit : p∣2^padicValNat 2 n+1 := by
    rw [eq,pow_mul]
    exact seed.trans (by simpa only [one_pow] using mult.nat_add_dvd_pow_add_pow (2^d) 1)
  have two : 2∣n := by
    by_contra no
    have z := Nat.factorization_eq_zero_of_not_dvd no
    rw [Nat.factorization_def _ Nat.prime_two] at z
    rw [z] at odd
    simp at odd
  have twom : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,perfect.2.ne'⟩
  have ps : 2∈sources n p := mem_filter.mpr ⟨twom,by rwa [Nat.factorization_def _ Nat.prime_two]⟩
  have pm := target_mem perfect prime (by omega) ps
  have pe : p∈sources n r := mem_filter.mpr ⟨pm,by rwa [simple perfect only pm (by omega) (by omega),pow_one]⟩
  have cert : ∀ t∈forced, Nat.Prime t ∧ t≠2 ∧ t≠3 := by decide
  obtain ⟨hr,r2,r3⟩ := cert r target
  obtain ⟨v,small,vs⟩ := occupied perfect only e target
  have equal := only_source perfect only hr r2 r3 pe vs
  omega

#print axioms forbid
/-- Every power with exponent at least six of a listed r passes the target's
purely arithmetic lower bound, every odd-multiple exclusion for 2≤b≤1000,
the two factor-count restrictions and the last large-factor test. -/
theorem sieve_survivors {r j : ℕ} (hr : r.Prime) (big : 1000<r) (mod3 : r%3=1) (hj : 6≤j) :
    1000^6<r^j ∧ Odd (r^j) ∧
    (∀ b : ℕ, 2≤b → b≤1000 → r^j%(2*b)≠b) ∧
    (((r^j).primeFactorsList.filter (fun p ↦ p%3=0)).length +
      ((r^j).primeFactorsList.filter (fun p ↦ p%3=2)).length = 0) ∧
    ¬ ∀ p ∈ (r^j).primeFactors, p≤1000 ∧ p%3≠1 := by
  have positive : 0<r := hr.pos
  have small : 1000^6<r^6 := Nat.pow_lt_pow_left big (by decide)
  refine ⟨small.trans_le (Nat.pow_le_pow_right positive hj), (hr.odd_of_ne_two (by omega)).pow,?_,?_,?_⟩
  · intro b lo hi eq
    have sum := Nat.mod_add_div (r^j) (2*b)
    rw [eq] at sum
    have divides : b∣r^j := by
      refine ⟨1+2*((r^j)/(2*b)),?_⟩
      calc
        r^j = b+(2*b)*(r^j/(2*b)) := sum.symm
        _ = b*(1+2*(r^j/(2*b))) := by ring
    obtain ⟨i,_,bi⟩ := (Nat.dvd_prime_pow hr).mp divides
    cases i with
    | zero => simp at bi; omega
    | succ i =>
      have high : r≤r^(i+1) := by simpa using Nat.pow_le_pow_right positive (Nat.succ_le_succ (Nat.zero_le i))
      omega
  · simp [hr.primeFactorsList_pow,mod3]
  · intro all
    have mem : r∈(r^j).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hr,dvd_pow_self _ (by omega),pow_ne_zero _ positive.ne'⟩
    exact (not_le_of_gt big) (all r mem).1

#print axioms sieve_survivors

end UnitaryEleven
