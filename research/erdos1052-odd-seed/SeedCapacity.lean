import ThreeAdicBalance
import OddLayer

/-! The supply of even components and factors of three bounds the number of forced prime-power layers. -/
namespace OddThreeBudget
open Finset

noncomputable def indices (a : ℕ) : Finset ℕ := by
  classical
  exact a.divisors.filter (fun d =>
    ∃ l k : ℕ, l.Prime ∧ Odd l ∧ l%3=2 ∧ d=l^(k+1))

def even_components (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => p%3=2 ∧ Even (n.factorization p))

theorem seed_demand {a n : ℕ} (odd : Odd a) (hn : n≠0) (seed : 2^a+1∣n) :
    (indices a).card ≤
      ((n.primeFactors.erase 2).filter (fun q => q%3=2)).card := by
  classical
  let P:=(n.primeFactors.erase 2).filter (fun q => q%3=2)
  have sub : indices a ⊆ P.image (fun q : ℕ => orderOf (-2 : ZMod q)) := by
    intro d hd
    obtain ⟨div,l,k,pl,ol,rl,eq⟩:=Finset.mem_filter.mp hd
    obtain ⟨v,av⟩:=(Nat.mem_divisors.mp div).1
    have ov : Odd v := (Nat.odd_mul.mp (av ▸ odd)).2
    obtain ⟨q,pq,mq,qd,ord⟩:=OddSeedLayer.layer l k pl rl ol
    rw [←eq] at qd ord
    have step : 2^d+1∣2^a+1 := by
      simpa only [av,pow_mul,one_pow] using ov.nat_add_dvd_pow_add_pow (2^d) 1
    have qn := qd.trans (step.trans seed)
    have q2 : q≠2 := by
      rintro rfl
      have dp : d≠0 := eq ▸ pow_ne_zero _ pl.ne_zero
      have de : 2∣2^d := dvd_pow_self _ dp
      exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right de).mpr qd)
    have mem : q∈P := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr ⟨pq,qn,hn⟩⟩,mq⟩
    exact Finset.mem_image.mpr ⟨q,mem,ord⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem aggregate {n : ℕ} (hp : Balanced n) (odd : Odd (padicValNat 2 n))
    :
    1 + padicValNat 3 (padicValNat 2 n) + (indices (padicValNat 2 n)).card ≤
      n.factorization 3+(even_components n).card := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun q => q%3=2)
  have parts := Finset.card_filter_add_card_filter_not (s:=P) (fun q => Odd (n.factorization q))
  have odds : P.filter (fun q => Odd (n.factorization q))=contributing n := by
    ext q; simp [P,contributing,and_assoc]
  have evens : P.filter (fun q => ¬Odd (n.factorization q))=even_components n := by
    ext q; simp [P,even_components,and_assoc]
  rw [odds,evens] at parts
  have bound := card_budget hp odd
  have demand := seed_demand odd hp.2.ne' (seed_divides hp odd)
  change _ ≤ P.card at demand
  omega

#print axioms seed_demand
#print axioms aggregate
end OddThreeBudget
