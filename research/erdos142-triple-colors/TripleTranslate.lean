import Mathlib

/-! A single reflected translate for the exceptional-progression budget.
The use of averaging over translates follows joshuadc11's Behrend covering reduction. -/
namespace TripleTranslate
open Finset

def sums (A D : Finset ℕ) := (A ×ˢ D).image (fun p => p.1+p.2)

theorem overlap {A D : Finset ℕ} (ha : A.Nonempty) (hd : D.Nonempty)
    (free : ThreeAPFree (D : Set ℕ)) :
    ∃ B⊆A, B.Nonempty ∧ ThreeAPFree (B : Set ℕ) ∧
      A.card*D.card ≤ (sums A D).card*B.card := by
  classical
  let F (s : ℕ) := (A ×ˢ D).filter (fun p => p.1+p.2=s)
  have hn : (sums A D).Nonempty := (ha.product hd).image _
  obtain ⟨s,hs,largest⟩ := (sums A D).exists_max_image (fun j => (F j).card) hn
  let B := (F s).image Prod.fst
  have inj : Set.InjOn Prod.fst (F s : Set (ℕ×ℕ)) := by
    rintro ⟨a,d⟩ had ⟨b,e⟩ hbe heq
    have u := (mem_filter.mp had).2
    have v := (mem_filter.mp hbe).2
    change a=b at heq
    change a+d=s at u
    change b+e=s at v
    congr 1; omega
  have cardB : B.card=(F s).card := card_image_of_injOn inj
  have lift {a : ℕ} (h : a∈B) : a∈A ∧ ∃ d∈D,a+d=s := by
    rcases mem_image.mp h with ⟨⟨b,d⟩,hbd,rfl⟩
    obtain ⟨pair,sum⟩ := mem_filter.mp hbd
    exact ⟨(mem_product.mp pair).1,d,(mem_product.mp pair).2,sum⟩
  have count : A.card*D.card ≤ (sums A D).card*B.card := by
    rw [cardB,←card_product,card_eq_sum_card_image (fun p : ℕ×ℕ => p.1+p.2)]
    calc _ ≤ ∑ _j∈sums A D,(F s).card := sum_le_sum (fun j hj => largest j hj)
         _ = _ := by simp
  have bn : B.Nonempty := card_pos.mp (by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,mul_zero] at count
    have := Nat.mul_pos (card_pos.mpr ha) (card_pos.mpr hd)
    omega)
  refine ⟨B,fun a h => (lift h).1,bn,?_,count⟩
  intro a ha b hb c hc eq
  obtain ⟨_,d,hd,ad⟩ := lift ha
  obtain ⟨_,e,he,be⟩ := lift hb
  obtain ⟨_,f,hf,cf⟩ := lift hc
  have de : d=e := free hd he hf (by omega)
  omega

theorem roth_size {N : ℕ} {A : Finset ℕ} (nonempty : A.Nonempty) (pos : 0<N)
    (rangeA : A⊆Icc 1 N) (small : N*A.card≤(rothNumberNat N)^2) :
    ∃ B⊆A, B.Nonempty ∧ ThreeAPFree (B : Set ℕ) ∧ A.card^3≤4*N*B.card^2 := by
  obtain ⟨D,rangeD,cardD,free⟩ := rothNumberNat_spec N
  have dn : D.Nonempty := card_pos.mp (by
    by_contra! zero
    have : rothNumberNat N=0 := cardD ▸ Nat.eq_zero_of_le_zero zero
    rw [this] at small
    have := Nat.mul_pos pos (card_pos.mpr nonempty)
    omega)
  obtain ⟨B,sub,bn,bf,h⟩ := overlap nonempty dn free
  have region : sums A D ⊆ Icc 1 (2*N) := by
    intro x hx
    obtain ⟨⟨a,d⟩,pair,rfl⟩ := mem_image.mp hx
    have aa := mem_Icc.mp (rangeA (mem_product.mp pair).1)
    have dd := mem_range.mp (rangeD (mem_product.mp pair).2)
    apply mem_Icc.mpr
    dsimp
    omega
  have bound : (sums A D).card≤2*N := (card_le_card region).trans (by simp)
  rw [cardD] at h
  have avg := h.trans (Nat.mul_le_mul_right B.card bound)
  refine ⟨B,sub,bn,bf,Nat.le_of_mul_le_mul_left (c:=N) ?_ pos⟩
  calc N*A.card^3 = A.card^2*(N*A.card) := by ring
       _ ≤ A.card^2*(rothNumberNat N)^2 := Nat.mul_le_mul_left _ small
       _ = (A.card*rothNumberNat N)^2 := by ring
       _ ≤ (2*N*B.card)^2 := Nat.pow_le_pow_left avg 2
       _ = N*(4*N*B.card^2) := by ring

theorem behrend_threshold {N : ℕ} {A : Finset ℕ}
    (small : (A.card : ℝ) ≤ N*Real.exp (-8*Real.sqrt (Real.log N))) :
    N*A.card ≤ (rothNumberNat N)^2 := by
  have h := Behrend.roth_lower_bound (N:=N)
  have expSq : Real.exp (-8*Real.sqrt (Real.log N)) =
      (Real.exp (-4*Real.sqrt (Real.log N)))^2 := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  rw [expSq] at small
  have goal : (N:ℝ)*A.card ≤ (rothNumberNat N:ℝ)^2 := by
    calc _ ≤ N*(N*(Real.exp (-4*Real.sqrt (Real.log N)))^2) :=
           mul_le_mul_of_nonneg_left small (by positivity)
         _ = ((N:ℝ)*Real.exp (-4*Real.sqrt (Real.log N)))^2 := by ring
         _ ≤ _ := pow_le_pow_left₀ (by positivity) h 2
  exact_mod_cast goal

#print axioms overlap
#print axioms roth_size
#print axioms behrend_threshold
end TripleTranslate
