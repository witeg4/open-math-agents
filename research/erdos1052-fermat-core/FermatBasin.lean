import FermatSeedRanks
import Mathlib.Logic.Relation

/-! A depth-independent charge for every prime whose odd-shift descendants hit a target. -/
namespace FermatBasin
open Finset

def weight (B : Finset ℕ) (n : ℕ) : ℕ := ∑ p∈B,n.factorization p

private theorem weight_mul (B : Finset ℕ) {x y : ℕ} (hx : x≠0) (hy : y≠0) :
    weight B (x*y) = weight B x + weight B y := by
  simp only [weight,Nat.factorization_mul hx hy,Finsupp.add_apply,sum_add_distrib]

private theorem weight_prod (B S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p∈S,f p≠0) :
    weight B (∏ p∈S,f p) = ∑ p∈S,weight B (f p) := by
  unfold weight
  simp only [Nat.factorization_prod hf,Finsupp.finsetSum_apply]
  exact sum_comm

private theorem weight_prime (B : Finset ℕ) {p : ℕ} (pr : p.Prime) :
    weight B p = if p∈B then 1 else 0 := by
  simp [weight,pr.factorization,Finsupp.single_apply]

def reaches (d : ℕ → ℕ) (T : Finset ℕ) (p : ℕ) : Prop :=
  ∃ t∈T,Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y∣d x) p t

noncomputable def basin (d : ℕ → ℕ) (T : Finset ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (reaches d T)

/-- A factor of U pays for hitting T once even when its first visit is
arbitrarily deep. Both weights use the same intrinsic reachability predicate. -/
theorem bound {c U : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c≠0) (hU : U≠0)
    (primes : ∀ p∈S,p.Prime) (pos : ∀ p∈S,d p≠0) (descent : ∀ p∈S,d p≤p)
    (balance : U*(∏ p∈S,d p)∣c*(∏ p∈S,p)) (T : Finset ℕ) (X : ℕ) :
    weight (basin d T X) U ≤ weight (basin d T X) c + (S ∩ T).card := by
  classical
  let B := basin d T X
  have ps := prod_ne_zero_iff.mpr (fun p hp => (primes p hp).ne_zero)
  have ds := prod_ne_zero_iff.mpr pos
  obtain ⟨k,eq⟩ := balance
  have hk : k≠0 := fun h => (mul_ne_zero hc ps) (by simpa [h] using eq)
  have val := congrArg (weight B) eq
  rw [weight_mul B hc ps,weight_mul B (mul_ne_zero hU ds) hk,weight_mul B hU ds,
    weight_prod B S _ (fun p hp => (primes p hp).ne_zero),weight_prod B S d pos] at val
  have lower (p : ℕ) (hp : p∈S) :
      weight B p ≤ weight B (d p) + (if p∈T then 1 else 0) := by
    rw [weight_prime B (primes _ hp)]
    by_cases inside : p∈B
    · rw [if_pos inside]
      by_cases target : p∈T
      · simp [target]
      rw [if_neg target,Nat.add_zero]
      obtain ⟨px,t,ht,walk⟩ := mem_filter.mp inside
      rcases walk.cases_head with same|⟨r,⟨prime,div⟩,tail⟩
      · exact (target (same ▸ ht)).elim
      have small := (Nat.le_of_dvd (Nat.pos_of_ne_zero (pos _ hp)) div).trans (descent _ hp)
      have rb : r∈B := mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt small (mem_range.mp px)),
        t,ht,tail⟩
      exact ((prime.dvd_iff_one_le_factorization (pos _ hp)).mp div).trans
        (single_le_sum (f:=fun j => (d p).factorization j) (fun _ _ => Nat.zero_le _) rb)
    · simp [inside]
  have bill := sum_le_sum lower
  rw [sum_add_distrib,←card_filter] at bill
  have eqT : S.filter (fun p => p∈T) = S ∩ T := by ext; simp
  rw [eqT] at bill
  change weight B U ≤ weight B c + (S ∩ T).card
  omega

#print axioms bound
end FermatBasin
