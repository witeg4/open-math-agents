import FermatSeedRanks
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

namespace FermatRootEnvelope
open Finset FermatSeedRanks

theorem terminal_count (S : Finset ℕ) (primes : ∀ p∈S,p.Prime) (H : ℕ) :
    (S.filter (fun p => p≤2^H ∧ ordCompl[2] (1+p)=1)).card≤H := by
  let T:=S.filter (fun p => p≤2^H ∧ ordCompl[2] (1+p)=1)
  let k:=fun p : ℕ => (1+p).factorization 2
  have exactpow (p) (hp : p∈T) : 2^(k p)=1+p := by
    have h:=Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
    change 2^(k p)*ordCompl[2] (1+p)=1+p at h
    simpa only [(mem_filter.mp hp).2.2,mul_one] using h
  have bounds (p) (hp : p∈T) : 0<k p ∧ k p≤H := by
    obtain ⟨ps,small,_⟩ := mem_filter.mp hp
    have pp := (primes _ ps).two_le
    have e := exactpow p hp
    constructor
    · by_contra! bad
      have z : k p=0 := by omega
      rw [z,pow_zero] at e
      omega
    · by_contra! high
      have h := Nat.pow_le_pow_right (by decide : 0<2) (show H+1≤k p by omega)
      rw [pow_succ,e] at h
      omega
  have bound : T.card≤(range H).card := by
    apply card_le_card_of_injOn (fun p => k p-1)
    · intro p hp
      have := bounds p hp
      exact mem_range.mpr (by change k p-1 < H; omega)
    · intro p hp q hq e
      have bp := bounds p hp
      have bq := bounds q hq
      change k p-1=k q-1 at e
      have ep := exactpow p hp
      have eq := exactpow q hq
      rw [show k p=k q by omega] at ep
      omega
  simpa only [card_range] using bound

theorem large_factors {D H N : ℕ} (hd : 0<D) (size : D<2^(N+1)) :
    H*(D.primeFactors.filter (fun p => 2^H<p)).card ≤ N := by
  let T := D.primeFactors.filter (fun p => 2^H<p)
  have sub : T⊆D.primeFactors := filter_subset ..
  have dv : (∏ p∈T,p)∣D := (prod_dvd_prod_of_subset _ _ (fun n : ℕ => n) sub).trans D.prod_primeFactors_dvd
  have bound : 2^(H*T.card)≤D := calc
    2^(H*T.card)=(2^H)^T.card := pow_mul ..
    _ = ∏ _p∈T,2^H := by simp
    _ ≤ ∏ p∈T,p := prod_le_prod' (fun p h => (mem_filter.mp h).2.le)
    _ ≤ D := Nat.le_of_dvd hd dv
  by_contra! bad
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show N+1≤H*T.card by exact bad)
  omega

theorem small_factors {D : ℕ} (hd : D≠0) (X : ℕ) :
    (D.primeFactors.filter (fun p => p≤X)).card ≤ mass X D := by
  let R:=D.primeFactors.filter (fun p => p≤X)
  have inside : R⊆range (X+1) := by
    intro p h
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  calc R.card = ∑ _p∈R,1 := by simp
       _ ≤ ∑ p∈R,D.factorization p := by
         apply sum_le_sum
         intro p hp
         have root := (mem_filter.mp hp).1
         exact ((Nat.prime_of_mem_primeFactors root).dvd_iff_one_le_factorization hd).mp
           (Nat.dvd_of_mem_primeFactors root)
       _ ≤ mass X D := sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ => Nat.zero_le _)

theorem envelope {D c H N : ℕ} {S : Finset ℕ} (hd : 0<D) (hh : 0<H)
    (size : D<2^(N+1)) (primes : ∀ p∈S,p.Prime)
    (cap : mass (2^H) D ≤ mass (2^H) c +
      (S.filter (fun p => p≤2^H ∧ ordCompl[2] (1+p)=1)).card) :
    D.primeFactors.card ≤ mass (2^H) c + H + N/H := by
  let low:=D.primeFactors.filter (fun p => p≤2^H)
  let high:=D.primeFactors.filter (fun p => 2^H<p)
  have s : low.card≤mass (2^H) c+H := (small_factors hd.ne' (2^H)).trans
    (cap.trans (Nat.add_le_add_left (terminal_count S primes H) _))
  have b : high.card≤N/H := (Nat.le_div_iff_mul_le hh).mpr
    (by simpa [mul_comm] using large_factors (H:=H) hd size)
  have cover : D.primeFactors⊆low∪high := by
    intro p hp
    rcases le_or_gt p (2^H) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add s b))

#print axioms envelope

#print axioms terminal_count
#print axioms large_factors
end FermatRootEnvelope
