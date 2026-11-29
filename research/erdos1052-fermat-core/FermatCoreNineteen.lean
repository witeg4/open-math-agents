import FermatProth
import Mathlib

namespace FermatCoreNineteen
open Finset
open FermatProth

private theorem no_square {S : Finset ℕ} (hS : ∀ p∈S,p.Prime) {q : ℕ} (hq : q.Prime) :
    ¬q^2∣∏ p∈S,p := by
  classical
  intro h
  by_cases hqS : q∈S
  · rw [← mul_prod_erase S (fun p => p) hqS] at h
    have h' : q∣∏ p∈S.erase q,p := (Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa [pow_two] using h)
    obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h'
    exact (ne_of_mem_erase hp) ((Nat.prime_dvd_prime_iff_eq hq (hS _ (mem_of_mem_erase hp))).mp dv).symm
  · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp ((dvd_pow_self q two_ne_zero).trans h)
    exact hqS (((Nat.prime_dvd_prime_iff_eq hq (hS _ hp)).mp dv).symm ▸ hp)

structure Forest (c : ℕ) (S : Finset ℕ) (U : ℕ) : Prop where
  root : ∀ p, p.Prime → p≠2 → ¬p∣c → p∣U → p∈S
  edge : ∀ p∈S,∀ r, r.Prime → r≠2 → ¬r∣c → r∣1+p → r∈S
  square : ∀ p∈S,∀ r, r.Prime → r≠2 → r^2∣1+p → r∣c

theorem forest {a c U : ℕ} {S : Finset ℕ} (primes : ∀ p∈S,p.Prime)
    (balance : U*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p)) : Forest c S U := by
  classical
  have external {r : ℕ} (pr : r.Prime) (diff : r≠2) (off : ¬r∣c) : r.Coprime (2*(2^a*c)) := by
    apply pr.coprime_iff_not_dvd.mpr
    have two : ¬r∣2 := fun d => diff ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left pr.ne_one)
    exact fun d => (pr.dvd_mul.mp d).elim two (fun e => (pr.dvd_mul.mp e).elim
      (fun h => two (pr.dvd_of_dvd_pow h)) off)
  have forced {r : ℕ} (pr : r.Prime) (diff : r≠2) (off : ¬r∣c)
      (hit : r∣U*(∏ p∈S,(1+p))) : r∈S := by
    rw [balance] at hit
    obtain ⟨p,ps,div⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp
      ((external pr diff off).dvd_of_dvd_mul_left hit)
    exact ((Nat.prime_dvd_prime_iff_eq pr (primes p ps)).mp div).symm ▸ ps
  refine ⟨fun r pr diff off hit => forced pr diff off (hit.mul_right _),
    fun p ps r pr diff off hit => forced pr diff off ((hit.trans (dvd_prod_of_mem _ ps)).mul_left _),?_⟩
  intro p ps r pr diff hit
  by_contra off
  have square := (hit.trans (dvd_prod_of_mem (fun x : ℕ => 1+x) ps)).mul_left U
  rw [balance] at square
  have dv := ((external pr diff off).pow_left 2).dvd_of_dvd_mul_left square
  exact no_square primes pr dv

def firstSupport : Finset ℕ := {70525124609,3467,17}
def secondSupport : Finset ℕ := {646730219521,323365109761,161682554881,149,5}

theorem two_supports {c U : ℕ} {S : Finset ℕ} (g : Forest c S U)
    (left : 70525124609∣U) (right : 646730219521∣U) :
    (∃ p∈firstSupport,p∣c) ∧ (∃ p∈secondSupport,p∣c) := by
  have leftPrime : Nat.Prime 70525124609 := by
    apply certificate (b:=2) (t:=19) (by decide) (by decide) (by decide)
    rw [←residue_correct]
    decide +kernel
  constructor
  · by_contra! off
    have root := g.root _ leftPrime (by decide) (off _ (by decide)) left
    have child := g.edge _ root 3467 (by norm_num) (by decide) (off _ (by decide)) (by decide)
    exact off 17 (by decide) (g.square _ child 17 (by decide) (by decide) (by decide))
  · by_contra! off
    have root := g.root _ root19 (by decide) (off _ (by decide)) right
    have a := g.edge _ root _ child19 (by decide) (off _ (by decide)) (by decide)
    have b := g.edge _ a _ grandchild19 (by decide) (off _ (by decide)) (by decide)
    have d := g.edge _ b 149 (by decide) (by decide) (off _ (by decide)) (by decide)
    exact off 5 (by decide) (g.square _ d 5 (by decide) (by decide) (by decide))

-- The product identity is @DPS0340's parent lemma sigma_power_two_times.
private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem index_nineteen {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (index : a.factorization 2=19) (primes : ∀ p∈S,p.Prime)
    (balance : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p)) : 2≤c.primeFactors.card := by
  let U := ∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p)
  have seed : 2^a+1∣U := by
    unfold U
    rw [sigma_power_two_times ha hc]
    exact dvd_mul_right _ _
  have decomp := Nat.ordProj_mul_ordCompl_eq_self a 2
  change 2^(a.factorization 2)*ordCompl[2] a=a at decomp
  rw [index] at decomp
  have odd : Odd (ordCompl[2] a) :=
    Nat.not_even_iff_odd.mp (fun even => Nat.not_dvd_ordCompl Nat.prime_two ha.ne' even.two_dvd)
  change Odd (a/2^a.factorization 2) at odd
  rw [index] at odd
  have fermat : 2^(2^19)+1 ∣ 2^a+1 := by
    have h : 2^(2^19)+1 ∣ (2^(2^19))^(a/2^19)+1 := by
      simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^(2^19)) 1
    rwa [←pow_mul, decomp] at h
  have toU (p : ℕ) (hit : 2^(2^19)%p=p-1) (big : 1<p) : p∣U := by
    have div : p∣2^(2^19)+1 := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      rw [Nat.add_mod,hit,Nat.mod_eq_of_lt big,show p-1+1=p by omega,Nat.mod_self]
    exact div.trans (fermat.trans seed)
  have leftPrime : Nat.Prime 70525124609 := by
    apply certificate (b:=2) (t:=19) (by decide) (by decide) (by decide)
    rw [←residue_correct]
    decide +kernel
  obtain ⟨⟨p,pm,pc⟩,⟨r,rm,rc⟩⟩ := two_supports (forest primes balance)
    (toU _ (by rw [←residue_correct]; decide +kernel) (by decide)) (toU _ (by rw [←residue_correct]; decide +kernel) (by decide))
  have pp : p.Prime := by
    simp [firstSupport] at pm
    rcases pm with h|h|h <;> subst p
    · exact leftPrime
    · norm_num
    · decide
  have rp : r.Prime := by
    simp [secondSupport] at rm
    rcases rm with h|h|h|h|h <;> subst r
    · exact root19
    · exact child19
    · exact grandchild19
    · decide
    · decide
  have ne : p≠r := fun eq => (disjoint_left.mp (by decide : Disjoint firstSupport secondSupport)) pm (by simpa [eq] using rm)
  have sub : ({p,r} : Finset ℕ)⊆c.primeFactors := by
    intro x hx
    rcases (show x=p ∨ x=r by simpa using hx) with h|h <;> subst x
    · exact Nat.mem_primeFactors.mpr ⟨pp,pc,hc.pos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨rp,rc,hc.pos.ne'⟩
  simpa [ne] using card_le_card sub

#print axioms index_nineteen
#print axioms two_supports
end FermatCoreNineteen
