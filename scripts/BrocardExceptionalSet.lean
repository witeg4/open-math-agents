import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Exceptional intervals between consecutive prime squares

For the mathematical argument and the analytic input from Järviniemi, see
BrocardExceptionalSet.md. The finite charging estimate is unconditional.
-/

namespace BrocardTransfer
open Finset Nat

def countWindow (p q : ℕ) := ((Ioo (p^2) (q^2)).filter Nat.Prime).card
def afterPrime (m : ℕ) := Nat.find (Nat.exists_infinite_primes (m+1))

private theorem after_spec (m : ℕ) : m+1 ≤ afterPrime m ∧ (afterPrime m).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (m+1))

private theorem after_le {m q : ℕ} (hq : q.Prime) (h : m<q) : afterPrime m ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (m+1)) ⟨h,hq⟩

private def EmptyBand (a b : ℕ) := ∀ x, a<x → x<b → ¬x.Prime

private lemma four_points {p q a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (lo : p^2<a) (ab : a<b) (bc : b<c) (cd : c<d) (hi : d<q^2) :
    4 ≤ countWindow p q := by
  have sub : {a,b,c,d} ⊆ (Ioo (p^2) (q^2)).filter Nat.Prime := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,by assumption⟩
  have hcard : ({a,b,c,d} : Finset ℕ).card=4 := by
    simp [ab.ne,bc.ne,cd.ne,(ab.trans bc).ne,(bc.trans cd).ne,((ab.trans bc).trans cd).ne]
  exact hcard ▸ card_le_card sub

private theorem band {p q : ℕ} (hp : 3≤p) (hq : p+2≤q)
    (bad : countWindow p q<4) : ∃ a b : ℕ, p^2≤a ∧ b≤(p+2)^2 ∧ p≤b-a ∧ a≤(b-a)^2 ∧ EmptyBand a b := by
  let a := p^2
  let b := p*(p+1)
  let c := (p+1)^2
  let d := (p+1)*(p+2)
  let e := (p+2)^2
  have h₁ : a+p=b := by dsimp [a,b]; ring
  have h₂ : b+(p+1)=c := by dsimp [b,c]; ring
  have h₃ : c+(p+1)=d := by dsimp [c,d]; ring
  have h₄ : d+(p+2)=e := by dsimp [d,e]; ring
  by_cases f : EmptyBand a b
  · exact ⟨a,b,le_rfl,by change b≤e; omega,by omega,by rw [show b-a=p by omega],f⟩
  by_cases g : EmptyBand b c
  · exact ⟨b,c,by change a≤b; omega,by change c≤e; omega,by omega,by rw [show c-b=p+1 by omega]; change b≤c; omega,g⟩
  by_cases h : EmptyBand c d
  · exact ⟨c,d,by change a≤c; omega,by change d≤e; omega,by omega,by rw [show d-c=p+1 by omega],h⟩
  by_cases j : EmptyBand d e
  · exact ⟨d,e,by change a≤d; omega,le_rfl,by omega,by rw [show e-d=p+2 by omega]; change d≤e; omega,j⟩
  simp only [EmptyBand,not_forall,not_not] at f g h j
  obtain ⟨x,hax,hxb,px⟩ := f
  obtain ⟨y,hby,hyc,py⟩ := g
  obtain ⟨z,hcz,hzd,pz⟩ := h
  obtain ⟨t,hdt,hte,pt⟩ := j
  have := four_points px py pz pt hax (by omega) (by omega) (by omega)
    (hte.trans_le (Nat.pow_le_pow_left hq 2))
  omega

private theorem covering_gap {a b : ℕ} (ha : 2≤a) (empty : EmptyBand a b) :
    ∃ u : ℕ, u.Prime ∧ u≤a ∧ b≤afterPrime u := by
  have non : (primesLE a).Nonempty := ⟨2,mem_primesLE.mpr ⟨ha,prime_two⟩⟩
  let u := (primesLE a).max' non
  have hu := mem_primesLE.mp ((primesLE a).max'_mem non)
  refine ⟨u,hu.2,hu.1,?_⟩
  by_contra! small
  have hs := after_spec u
  have big : a<afterPrime u := by
    by_contra! h
    have m := (primesLE a).le_max' (afterPrime u) (mem_primesLE.mpr ⟨h,hs.2⟩)
    change afterPrime u≤u at m
    omega
  exact empty _ big small hs.2

/-- The left endpoint of a prime gap large enough to cover a square root. -/
def largeGaps (X : ℕ) := (primesLE X).filter fun u => u≤(afterPrime u-u)^2
def exceptional (Y : ℕ) := (Icc Y (2*Y)).filter fun p => p.Prime ∧ countWindow p (afterPrime p)<4

private theorem spaced {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h3 : 3≤p) (h : p<q) : p+2≤q := by
  have a := hp.odd_of_ne_two (by omega)
  have b := hq.odd_of_ne_two (by omega)
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  omega


/-- Disjoint empty intervals charge integer positions to long consecutive
prime gaps. A single gap may receive more than one charge. -/
theorem exception_charge (Y : ℕ) (hY : 3≤Y) :
    Y*(exceptional Y).card ≤ ∑ u ∈ largeGaps ((2*Y+2)^2), (afterPrime u-u) := by
  classical
  let E := exceptional Y
  let X := (2*Y+2)^2
  let P := ↥E
  have info (p : P) : p.val.Prime ∧ Y≤p.val ∧ p.val≤2*Y ∧ countWindow p.val (afterPrime p.val)<4 := by
    obtain ⟨h,m⟩ := mem_filter.mp p.property
    exact ⟨m.1,(mem_Icc.mp h).1,(mem_Icc.mp h).2,m.2⟩
  have chooseBand (p : P) := band (p:=p.val) (q:=afterPrime p.val) (by have := (info p).2.1; omega)
    (spaced (info p).1 (after_spec _).2 (by have := (info p).2.1; omega) (after_spec _).1) (info p).2.2.2
  choose a b hpa hbq length sq free using chooseBand
  let box (p : P) := Ioc (a p) (b p)
  have separate (p q : P) (lt : p.val<q.val) : Disjoint (box p) (box q) := by
    have space := spaced (info p).1 (info q).1 (by have := (info p).2.1; omega) lt
    have h := (hbq p).trans ((Nat.pow_le_pow_left space 2).trans (hpa q))
    apply disjoint_left.mpr
    intro i hi hj
    exact (not_lt_of_ge ((mem_Ioc.mp hi).2.trans h)) (mem_Ioc.mp hj).1
  have dis : (Set.univ : Set P).PairwiseDisjoint box := by
    intro p _ q _ h
    rcases Nat.lt_or_gt_of_ne (fun e => h (Subtype.ext e)) with lt | gt
    · exact separate p q lt
    · exact (separate q p gt).symm
  let gaps (u : ℕ) := Ioc u (afterPrime u)
  have sub : univ.biUnion box ⊆ (largeGaps X).biUnion gaps := by
    intro i hi
    obtain ⟨p,_,hi⟩ := mem_biUnion.mp hi
    have pa := hpa p
    have h3 : 3≤p.val := hY.trans (info p).2.1
    obtain ⟨u,pu,ua,bv⟩ := covering_gap (by nlinarith) (free p)
    have ab : a p ≤ b p := by have := length p; omega
    have ux : u ≤ X := ua.trans (ab.trans ((hbq p).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (info p).2.2.1 2) 2)))
    have covered : b p-a p ≤ afterPrime u-u := by omega
    have rich := ua.trans ((sq p).trans (Nat.pow_le_pow_left covered 2))
    apply mem_biUnion.mpr
    exact ⟨u,mem_filter.mpr ⟨mem_primesLE.mpr ⟨ux,pu⟩,rich⟩,
      mem_Ioc.mpr ⟨ua.trans_lt (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans bv⟩⟩
  calc
    _ = ∑ _p : P, Y := by simp [P,E,Nat.mul_comm]
    _ ≤ ∑ p : P, (box p).card := by
      apply sum_le_sum
      intro p _
      simpa [box] using (info p).2.1.trans (length p)
    _ = (univ.biUnion box).card := (card_biUnion (by simpa using dis)).symm
    _ ≤ ((largeGaps X).biUnion gaps).card := card_le_card sub
    _ ≤ ∑ u ∈ largeGaps X, (gaps u).card := card_biUnion_le
    _ = _ := by simp [gaps,X]


def gapMass (x : ℕ) := ∑ u ∈ largeGaps x, (afterPrime u-u)
def blockMass (x : ℕ) := ∑ u ∈ (Ioc x (2*x)).filter (fun u => u.Prime ∧ x≤(afterPrime u-u)^2), (afterPrime u-u)

private lemma mass_mono : Monotone gapMass := by
  intro m n h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    exact mem_filter.mpr ⟨primesLE_mono h (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
  · simp

private lemma mass_double (x : ℕ) : gapMass (2*x) ≤ gapMass x + blockMass x := by
  let B := (Ioc x (2*x)).filter (fun u => u.Prime ∧ x≤(afterPrime u-u)^2)
  have sub : largeGaps (2*x) ⊆ largeGaps x ∪ B := by
    intro u hu
    obtain ⟨hp,hsize⟩ := mem_filter.mp hu
    obtain ⟨upper,pr⟩ := mem_primesLE.mp hp
    by_cases small : u≤x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_primesLE.mpr ⟨small,pr⟩,hsize⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,upper⟩,pr,by omega⟩)
  have dis : Disjoint (largeGaps x) B := by
    apply disjoint_left.mpr
    intro u hu hB
    exact (not_lt_of_ge (mem_primesLE.mp (mem_filter.mp hu).1).1) (mem_Ioc.mp (mem_filter.mp hB).1).1
  change _ ≤ (∑ u ∈ largeGaps x, (afterPrime u-u)) + ∑ u ∈ B, (afterPrime u-u)
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg sub (by simp)

/-- Summing dyadic large-gap estimates gives a uniform global estimate. -/
theorem globalize {C a : ℝ} (hC : 0≤C) (ha : 0<a)
    (h : ∀ j : ℕ, (blockMass (2^j) : ℝ) ≤ C * (2^j : ℕ)^a) :
    ∀ x : ℕ, 1 ≤ x → (gapMass x : ℝ) ≤
      (C * (2:ℝ)^a / ((2:ℝ)^a-1)) * (x:ℝ)^a := by
  let b := (2:ℝ)^a
  have hb : 1<b := Real.one_lt_rpow (by norm_num) ha
  have hb0 : 0<b-1 := by linarith
  have geom (j : ℕ) : (gapMass (2^j) : ℝ) ≤ C*(b^j-1)/(b-1) := by
    induction j with
    | zero =>
      have zero : gapMass 1 = 0 := by
        simp [gapMass,largeGaps,show primesLE 1 = ∅ by decide]
      simp [zero]
    | succ j ih =>
      have hm := mass_double (2^j)
      rw [← pow_succ'] at hm
      have hc : (gapMass (2^(j+1)) : ℝ) ≤ gapMass (2^j)+blockMass (2^j) := by exact_mod_cast hm
      have poweq : (((2^j : ℕ):ℝ)^a) = b^j := by
        push_cast
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
      have step := h j
      rw [poweq] at step
      calc
        _ ≤ _ := hc
        _ ≤ C*(b^j-1)/(b-1)+C*b^j := add_le_add ih step
        _ = _ := by rw [pow_succ]; field_simp; ring
  intro x hx
  let j := Nat.log 2 x
  have lower : 2^j≤x := Nat.pow_log_le_self 2 (by omega)
  have upper : x≤2^(j+1) := (Nat.lt_pow_succ_log_self (by decide) x).le
  have mono : (gapMass x : ℝ) ≤ gapMass (2^(j+1)) := by exact_mod_cast mass_mono upper
  have power : b^j ≤ (x:ℝ)^a := by
    have eq : b^j = ((2:ℝ)^j)^a := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),mul_comm,Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
    rw [eq]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast lower) ha.le
  calc
    _ ≤ _ := mono.trans (geom _)
    _ ≤ C*(b^j*b)/(b-1) := by rw [pow_succ]; gcongr; linarith
    _ = (C*b/(b-1))*b^j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left power (by positivity)

/-- This transfer uses only the global large-gap length estimate as analytic input. -/
theorem power_transfer (Y : ℕ) (hY : 3≤Y) (C a : ℝ) (hC : 0≤C) (ha : 0≤a)
    (est : (gapMass ((2*Y+2)^2) : ℝ) ≤ C*(((2*Y+2)^2:ℕ):ℝ)^a) :
    ((exceptional Y).card:ℝ) ≤ C*9^a*(Y:ℝ)^(2*a-1) := by
  have y : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have rhs : (Y:ℝ)*(exceptional Y).card ≤ gapMass ((2*Y+2)^2) := by exact_mod_cast exception_charge Y hY
  have coarse : (((2*Y+2)^2:ℕ):ℝ) ≤ 9*(Y:ℝ)^2 := by
    push_cast
    have yy : (3:ℝ)≤Y := by exact_mod_cast hY
    nlinarith [sq_nonneg ((Y:ℝ)-3),mul_nonneg (sub_nonneg.mpr yy) y.le]
  rw [Real.rpow_sub_one y.ne',← mul_div_assoc]
  apply (le_div_iff₀ y).2
  rw [mul_comm]
  calc
    _ ≤ _ := rhs.trans est
    _ ≤ C*(9*(Y:ℝ)^2)^a := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) coarse ha) hC
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤9) (by positivity),← Real.rpow_natCast_mul y.le]; norm_num; ring


/-- The next-prime convention agrees with the formal conjecture's indexing. -/
theorem after_nth (n : ℕ) : afterPrime (nth Nat.Prime n) = nth Nat.Prime (n+1) := by
  let p := nth Nat.Prime n
  have mono := nth_strictMono infinite_setOfPred_prime
  have ps := after_spec p
  apply le_antisymm (after_le (prime_nth_prime _) (mono (Nat.lt_succ_self n)))
  let j := Nat.count Nat.Prime (afterPrime p)
  have h : nth Nat.Prime j = afterPrime p := Nat.nth_count ps.2
  have hj : n<j := mono.lt_iff_lt.mp (by rw [h]; exact ps.1)
  exact (mono.monotone hj).trans_eq h

/-- Järviniemi's dyadic exponent 0.57 gives exceptional-set exponent 0.14.
An epsilon loss is allowed in both estimates. -/
theorem exceptional_exponent (ε : ℝ) (hε : 0<ε)
    (input : ∃ C : ℝ, 0≤C ∧ ∀ j : ℕ,
      (blockMass (2^j):ℝ) ≤ C * ((2^j:ℕ):ℝ)^((57:ℝ)/100+ε/2)) :
    ∃ D : ℝ, 0≤D ∧ ∀ Y : ℕ, 3≤Y →
      ((exceptional Y).card : ℝ) ≤ D*(Y:ℝ)^((14:ℝ)/100+ε) := by
  obtain ⟨C,hC,h⟩ := input
  let a := (57:ℝ)/100+ε/2
  let B := C*2^a/(2^a-1)
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 1<(2:ℝ)^a := Real.one_lt_rpow (by norm_num) ha
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨B*9^a,by positivity,?_⟩
  intro Y hY
  have g := globalize hC ha h ((2*Y+2)^2) (show 0 < (2*Y+2)^2 by positivity)
  have e := power_transfer Y hY B a hB ha.le g
  rwa [show 2*a-1=(14:ℝ)/100+ε by dsimp [a]; ring] at e

end BrocardTransfer
#print axioms BrocardTransfer.exception_charge

#print axioms BrocardTransfer.power_transfer
#print axioms BrocardTransfer.globalize

#print axioms BrocardTransfer.exceptional_exponent
