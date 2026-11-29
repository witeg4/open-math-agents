import Lcp
namespace CeilingWords

def code (L : ℕ) (x : Fin (3^L)) (j : Fin L) : Fin 3 := ⟨(g^[j.val] x.val)%3,by omega⟩

theorem code_inj (L : ℕ) : Function.Injective (code L) := by
  intro x y eq
  have ordered {a b : Fin (3^L)} (lt : a.val<b.val) (same : code L a=code L b) : False := by
    apply distinct (L:=L) lt (by have := b.isLt;omega)
    intro j hj
    exact congrArg Fin.val (congrFun same ⟨j,hj⟩)
  apply Fin.ext
  by_contra h
  rcases lt_or_gt_of_ne h with ab|ba
  · exact ordered ab eq
  · exact ordered ba eq.symm

noncomputable def coding (L : ℕ) : Fin (3^L) ≃ (Fin L → Fin 3) :=
  Equiv.ofBijective (code L) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨code_inj _,by simp⟩)

def Survivors (L : ℕ) := {x : Fin (3^L) // ∀ j : Fin L, (code L x j).val≠0}

noncomputable def survivorCode (L : ℕ) : Survivors L ≃ (Fin L → Fin 2) where
  toFun x j := ⟨(code L x.val j).val-1,by have := (code L x.val j).isLt;omega⟩
  invFun b := ⟨(coding L).symm (fun j => (b j).succ),by
    intro j
    have h:=congrFun ((coding L).apply_symm_apply (fun j => (b j).succ)) j
    change code L _ j=(b j).succ at h
    rw [h]
    simp⟩
  left_inv x := by
    apply Subtype.ext
    apply (coding L).injective
    rw [Equiv.apply_symm_apply]
    funext j
    apply Fin.ext
    change (code L x.val j).val-1+1=(code L x.val j).val
    have := x.property j
    omega
  right_inv b := by
    funext j
    apply Fin.ext
    change (code L _ j).val-1=(b j).val
    have h:=congrFun ((coding L).apply_symm_apply (fun j => (b j).succ)) j
    change code L _ j=(b j).succ at h
    rw [h]
    simp

theorem survivor_count (L : ℕ) : Nat.card (Survivors L)=2^L := by
  rw [Nat.card_congr (survivorCode L)]
  simp

end CeilingWords
