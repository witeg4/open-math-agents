import Fixed243Initial
import Fixed243Search
import Mathlib.Data.List.Dedup

/-! Recover a sublist whose charges are exactly the shifts in the slab. -/
namespace Fixed243Selection
open Finset Fixed243Search Fixed243Initial

abbrev Pair := ℕ × ℕ
def tagged (p : ℕ) : Pair := (p,shift p)
def selected (xs : List Pair) (C : Finset ℕ) : List Pair :=
  (xs.filter (fun z => decide (z.1∈C ∧ z.2=shift z.1))).dedup

theorem sub (xs : List Pair) (C : Finset ℕ) : (selected xs C).Sublist xs :=
  (List.dedup_sublist _).trans (List.filter_sublist ..)

theorem mem {z : Pair} {xs : List Pair} {C : Finset ℕ} (h : z∈selected xs C) :
    z.1∈C ∧ z.2=shift z.1 := by
  simp only [selected,List.mem_dedup,List.mem_filter,decide_eq_true_eq] at h
  exact h.2

theorem set_eq {xs : List Pair} {C : Finset ℕ} (coverage : ∀ p∈C,tagged p∈xs) :
    (selected xs C).toFinset=C.image tagged := by
  ext z
  simp only [List.mem_toFinset,selected,List.mem_dedup,List.mem_filter,decide_eq_true_eq,mem_image]
  constructor
  · rintro ⟨_,hC,he⟩
    exact ⟨z.1,hC,Prod.ext rfl he.symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨coverage p hp,hp,rfl⟩

theorem product {M : Type*} [CommMonoid M] (f : Pair → M)
    {xs : List Pair} {C : Finset ℕ} (coverage : ∀ p∈C,tagged p∈xs) :
    ((selected xs C).map f).prod = ∏ p∈C,f (tagged p) := by
  have nd : (selected xs C).Nodup := List.nodup_dedup _
  rw [←List.prod_toFinset f nd,set_eq coverage]
  apply prod_image
  intro a _ b _ eq
  exact congrArg Prod.fst eq

end Fixed243Selection
