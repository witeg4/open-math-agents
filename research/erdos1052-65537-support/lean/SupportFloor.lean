import Mathlib

namespace EightFloor
open Finset

private theorem factor_mono {x y a b : ℚ} (bx : b+2<x) (by' : b+2<y)
    (ay : a≤b) (xy : x≤y) (aa : 0≤a) :
    (y+1)/(y-2-a) ≤ (x+1)/(x-2-b) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr xy) (show 0≤a+3 by linarith),
    mul_nonneg (sub_nonneg.mpr ay) (show 0≤y+1 by linarith)]

theorem lower {S : Finset ℕ} {z r c k : ℕ} (w : 65537∈S) (rm : r∈S) (zm : z∈S)
    (wr : 65537≠r) (wz : 65537≠z) (rz : r≠z) (mc : c≤S.card)
    (safe : ∀ q∈S,S.card+3 ≤ q)
    (upper : ∏ q∈S,(((q:ℚ)+1)/((q:ℚ)-2-S.card)) ≤ 2101/2097)
    (fails : (2101/2097:ℚ)<(65538/(65537-2-(c:ℚ)))*
      (((r:ℚ)+1)/(r-2-c))*(((k:ℚ)+1)/(k-2-c))) :
    k<z := by
  classical
  by_contra! zk
  let f := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-2-S.card)
  have pos {q : ℕ} (qm : q∈S) : (S.card:ℚ)+2<q := by
    have h : (S.card:ℚ)+3≤q := by exact_mod_cast safe q qm
    linarith
  have one {q : ℕ} (qm : q∈S) : 1≤f q := by
    have h := pos qm
    apply (one_le_div (by linarith : 0<(q:ℚ)-2-S.card)).mpr
    have non : (0:ℚ)≤S.card := by positivity
    linarith
  have sub : ({65537,r,z}:Finset ℕ)⊆S := by
    intro q qmem
    simp only [mem_insert,mem_singleton] at qmem
    rcases qmem with rfl|rfl|rfl
    · exact w
    · exact rm
    · exact zm
  have subprod := prod_le_prod_of_subset_of_one_le (f:=f) sub
    (fun _ h => zero_le_one.trans (one (sub h))) (fun _ h _ => one h)
  rw [prod_insert (by simp [wr,wz]),prod_pair rz] at subprod
  have cc : (c:ℚ)≤S.card := by exact_mod_cast mc
  have cn : (0:ℚ)≤c := by positivity
  have comp {x y : ℕ} (xm : x∈S) (xy : x≤y) :
      ((y:ℚ)+1)/(y-2-c) ≤ f x := by
    have e : (x:ℚ)≤y := by exact_mod_cast xy
    exact factor_mono (pos xm) ((pos xm).trans_le e) cc e cn
  have pw := comp w (le_refl 65537)
  have pr := comp rm (le_refl r)
  have pz := comp zm zk
  have nn {x y : ℕ} (xm : x∈S) (xy : x≤y) : 0≤((y:ℚ)+1)/(y-2-c) := by
    have e : (x:ℚ)≤y := by exact_mod_cast xy
    have h := pos xm
    exact div_nonneg (by positivity) (by linarith)
  have product := mul_le_mul pw (mul_le_mul pr pz (nn zm zk) (zero_le_one.trans (one rm)))
    (mul_nonneg (nn rm (le_refl r)) (nn zm zk)) (zero_le_one.trans (one w))
  norm_num only [Nat.cast_ofNat] at product
  rw [←mul_assoc] at product
  norm_num only [show (65537:ℚ)-2=65535 by norm_num] at fails
  exact (not_lt_of_ge (product.trans (subprod.trans upper))) fails

end EightFloor
