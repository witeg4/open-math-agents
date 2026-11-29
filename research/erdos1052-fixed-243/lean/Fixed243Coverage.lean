import Fixed243PrimeTest
import Fixed243Divisors
import Fixed243Slab
import Fixed243Initial

/-! Completeness of the numerical enumeration in a dyadic interval. -/
namespace Fixed243Coverage
open Finset Fixed243Search Fixed243Divisors Fixed243PrimeTest Fixed243Initial

theorem recover {L p d b : ℕ} (pos : 0<d) (eqn : p+1=2^(b+1)*d)
    (lo : L≤p) (hi : p<2*L) : (L/d).log2=b := by
  have low : 2^b≤L/d := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [pow_succ] at eqn
    nlinarith
  have high : L/d<2^(b+1) := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have nonzero : L/d≠0 := by
    have positive : 0<(2:ℕ)^b := by positivity
    omega
  exact (Nat.log2_eq_iff nonzero).mpr ⟨low,high⟩

theorem grow_mem {L p : ℕ} {labels : List ℕ} (prime : p.Prime) (odd : p≠2)
    (pr : ∀ r∈labels,r.Prime) (div : shift p∣labels.prod)
    (lo : L≤p) (hi : p<2*L) (exc : p≠23 ∧ p≠31 ∧ p≠61 ∧ p≠367 ∧ p≠5503) :
    (p,shift p)∈grow L labels := by
  have even : 2∣p+1 := by obtain ⟨j,hj⟩ := prime.odd_of_ne_two odd; exact ⟨j+1,by omega⟩
  have vb := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  obtain ⟨b,hb⟩ : ∃ b,(p+1).factorization 2=b+1 := ⟨(p+1).factorization 2-1,by omega⟩
  have decomp := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  change 2^((p+1).factorization 2)*shift p=p+1 at decomp
  rw [hb] at decomp
  have pos := Nat.ordCompl_pos 2 (by omega : p+1≠0)
  have log := recover (d:=shift p) pos decomp.symm lo hi
  unfold grow
  apply List.mem_filterMap.mpr
  refine ⟨shift p,complete labels pr div,?_⟩
  dsimp only
  rw [log,show 2^(b+1)*shift p-1=p by omega]
  exact if_pos ⟨lo,hi,exc.1,exc.2.1,exc.2.2.1,exc.2.2.2.1,exc.2.2.2.2,probable prime⟩

private theorem folded_le (f : ℕ → ℕ → ℕ) (low : ∀ a d,f a d≤a) (ds : List ℕ) (a : ℕ) :
    ds.foldl f a ≤ a := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih => exact (ih _).trans (low ..)

private theorem folded_hit (f : ℕ → ℕ → ℕ) (low : ∀ a d,f a d≤a)
    (ds : List ℕ) {d R : ℕ} (mem : d∈ds) (hit : ∀ a,f a d≤R) (a : ℕ) :
    ds.foldl f a ≤ R := by
  induction ds generalizing a with
  | nil => simp at mem
  | cons v ds ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst v; exact (folded_le f low ds _).trans (hit a)
    · exact ih later _

theorem root_lower {L h R : ℕ} {labels : List ℕ} (pr : ∀ p∈labels,p.Prime)
    (prime : R.Prime) (size : 2^34+1≤R) (form : R=6*h-1) (mod : (R-1)%2^34=0)
    (dichotomy : h∣labels.prod ∨ L≤h) : rootLower L labels≤R := by
  let f := fun best d : ℕ =>
    let r:=6*d-1
    if 2^34+1≤r ∧ (r-1)%2^34=0 ∧ possible r then min best r else best
  have low : ∀ a d,f a d≤a := by intro a d; dsimp [f]; split <;> simp
  change (divisors labels).foldl f _≤R
  rcases dichotomy with dv|big
  · apply folded_hit f low _ (complete labels pr dv)
    intro b
    dsimp only [f]
    rw [←form,if_pos ⟨size,mod,probable prime⟩]
    exact min_le_right ..
  · exact (folded_le f low _ _).trans (max_le size ((Nat.sub_le_sub_right (Nat.mul_le_mul_left 6 big) 1).trans_eq form.symm))

#print axioms grow_mem
#print axioms root_lower
end Fixed243Coverage
