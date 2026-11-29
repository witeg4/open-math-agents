import Fixed243Coverage
import Fixed243Fractions
import Fixed243Tail

/-! A genuine residual support survives the two rational cutoffs. -/
namespace Fixed243Real
open Finset Fixed243Initial Fixed243Potential Fixed243Search Fixed243Fractions Fixed243Terminals

structure Witness (L : ℕ) (s : State) where
  a : ℕ
  R : ℕ
  h : ℕ
  Q : Finset ℕ
  apos : 128≤a
  primeR : R.Prime
  bigR : 2^34+1≤R
  formR : R=6*h-1
  modR : (R-1)%2^34=0
  tags : ∀ p∈s.labels,p.Prime
  numpos : 0<s.num
  denpos : 0<s.den
  prime : ∀ p∈Q,p.Prime ∧ p≠2
  above : ∀ p∈Q,L≤p
  exc : ∀ p∈Q,p≠23 ∧ p≠31 ∧ p≠61 ∧ p≠367 ∧ p≠5503
  bal : h*(∏ p∈Q,shift p)∣s.labels.prod*(∏ p∈Q,p)
  abundance : frac 243 122=ratio (2^a)*ratio R*frac s.num s.den*(∏ p∈Q,ratio p)

theorem root_pos (L : ℕ) (labels : List ℕ) (large : 3≤L) : 0<rootLower L labels := by
  unfold rootLower
  generalize divisors labels=ds
  have base : 0<max (2^34+1) (6*L-1) := lt_of_lt_of_le (by decide : 0<2^34+1) (le_max_left ..)
  generalize max (2^34+1) (6*L-1)=v at *
  induction ds generalizing v with
  | nil => exact base
  | cons d ds ih =>
    apply ih
    dsimp
    split
    · apply lt_min base
      omega
    · exact base

theorem geom_eq {L : ℕ} (large : 3≤L) : geom L = frac L (L-2) := by
  obtain ⟨k,rfl⟩ : ∃ k,L=k+3 := ⟨L-3,by omega⟩
  unfold geom frac
  rw [show k+3-2=k+1 by omega]
  push_cast
  field_simp
  <;> ring

theorem lower {L : ℕ} {s : State} (v : Witness L s) : 122*s.num<243*s.den := by
  have plus (p : ℕ) (hp : 0<p) : 1<ratio p := by
    unfold ratio
    have : (0:ℚ≥0)<p := by exact_mod_cast hp
    exact lt_add_of_pos_right _ (div_pos zero_lt_one this)
  have one : 1≤∏ p∈v.Q,ratio p := one_le_prod' (fun p hp => (plus _ (v.prime p hp).1.pos).le)
  have fpos : 0<frac s.num s.den := by
    unfold frac
    exact div_pos (by exact_mod_cast v.numpos) (by exact_mod_cast v.denpos)
  have lt : frac s.num s.den < frac 243 122 := by
    rw [v.abundance]
    calc
      _ = 1 * frac s.num s.den := (one_mul _).symm
      _ < ratio (2^v.a)*ratio v.R*frac s.num s.den := by
        apply mul_lt_mul_of_pos_right _ fpos
        exact one_lt_mul_of_lt_of_le (plus _ (by positivity)) (plus _ v.primeR.pos).le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) one
  simpa [Nat.mul_comm] using (frac_lt v.denpos (by decide : 0<122)).mp lt

theorem upper {L k : ℕ} {s : State} (v : Witness L s) (form : L=2^k) (large : 3≤L) :
    upperPass L s=true := by
  let r:=rootLower L s.labels
  have rp : 0<r := root_pos _ _ large
  have hp : 0<v.h := by have := v.formR; have := v.primeR.pos; omega
  have dich : v.h∣s.labels.prod ∨ L≤v.h := by
    by_cases small : v.h<L
    · exact Or.inl (Fixed243Slab.represented hp small (fun p h => (v.prime p h).1) v.above v.bal)
    · exact Or.inr (by omega)
  have rle : r≤v.R := Fixed243Coverage.root_lower v.tags v.primeR v.bigR v.formR v.modR dich
  have div := (dvd_mul_left (∏ p∈v.Q,shift p) v.h).trans v.bal
  have rest := Fixed243Tail.total form large v.tags v.prime v.above div
  have bd : frac 243 122 ≤ ratio (2^128)*ratio r*frac s.num s.den*(cap L^s.labels.length*geom L) := by
    rw [v.abundance]
    gcongr
    · exact ratio_antitone (by positivity) (Nat.pow_le_pow_right (by decide) v.apos)
    · exact ratio_antitone rp rle
  rw [ratio_eq (by decide : 0<2^128),ratio_eq rp,cap_eq (by omega : 2≤L),geom_eq large,
    pow_frac] at bd
  simp only [mul_frac] at bd
  have pos : 0<2^128*r*s.den*((L-1)^s.labels.length*(L-2)) := by
    have := v.denpos
    have : 0<L-1 := by omega
    have : 0<L-2 := by omega
    positivity
  have cross := (frac_le (by decide : 0<122) pos).mp bd
  apply decide_eq_true
  change 243*s.den*2^128*r*(L-1)^s.labels.length*(L-2) ≤
    122*s.num*(2^128+1)*(r+1)*(L+1)^s.labels.length*L
  convert cross using 1 <;> ring

end Fixed243Real
