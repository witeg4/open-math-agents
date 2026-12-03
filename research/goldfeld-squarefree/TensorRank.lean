import Mathlib

/-! Free directions in a finitely generated abelian group survive in its Kummer tensor. -/

open Module TensorProduct

namespace KummerRank

/-- The free rank contributes a split copy of the coefficient group in each coordinate. -/
theorem tensor_free_part (M A : Type*) [AddCommGroup M] [Module.Finite ℤ (M ⧸ Submodule.torsion ℤ M)] [AddCommGroup A] :
    ∃ f : (Fin (finrank ℤ M) → A) →ₗ[ℤ] A ⊗[ℤ] M, Function.Injective f := by
  classical
  let T := Submodule.torsion ℤ M
  let Q := M ⧸ T
  have rankEq : finrank ℤ Q = finrank ℤ M := finrank_quotient_eq_of_le_torsion le_rfl
  let b := (Module.finBasis ℤ Q).reindex (finCongr rankEq)
  let c := b.equivFun
  let project : M →ₗ[ℤ] (Fin (finrank ℤ M) → ℤ) := c.toLinearMap.comp T.mkQ
  have surj : Function.Surjective project := c.surjective.comp T.mkQ_surjective
  obtain ⟨lift,hl⟩ := project.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  have hl' : (project.lTensor A).comp (lift.lTensor A) = LinearMap.id := by
    rw [← LinearMap.lTensor_comp,hl,LinearMap.lTensor_id]
  have inj : Function.Injective (lift.lTensor A) := by
    apply Function.LeftInverse.injective (f := lift.lTensor A) (g := project.lTensor A)
    intro x
    exact LinearMap.congr_fun hl' x
  let v := (TensorProduct.piScalarRight ℤ ℤ A (Fin (finrank ℤ M))).symm
  exact ⟨(lift.lTensor A).comp v.toLinearMap,inj.comp v.injective⟩

/-- The dyadic torsion subgroup of the unit circle, a model of the Prüfer 2-group. -/
abbrev DyadicCircle := Submodule.torsion' ℤ UnitAddCircle (Submonoid.powers (2 : ℤ))

/-- The dyadic group contains each cyclic group of order 2^k. -/
noncomputable def dyadicLevel (k : ℕ) : ZMod (2^k) →ₗ[ℤ] DyadicCircle :=
  (ZMod.toAddCircle (N:=2^k)).toIntLinearMap.codRestrict _ (by
    intro x
    refine ⟨⟨(2 : ℤ)^k,⟨k,rfl⟩⟩,?_⟩
    change (2 : ℤ)^k • ZMod.toAddCircle x = 0
    rw [← map_zsmul]
    have z : (2 : ZMod (2^k))^k = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^k)
    simp [zsmul_eq_mul,z])

/-- Every finite 2-power level of a rank-r group injects into its dyadic tensor. -/
theorem finite_levels (M : Type*) [AddCommGroup M] [Module.Finite ℤ (M ⧸ Submodule.torsion ℤ M)] (k : ℕ) :
    ∃ f : (Fin (finrank ℤ M) → ZMod (2^k)) →ₗ[ℤ] DyadicCircle ⊗[ℤ] M,
      Function.Injective f := by
  obtain ⟨f,hf⟩ := tensor_free_part M DyadicCircle
  let u := (dyadicLevel k).compLeft (Fin (finrank ℤ M))
  refine ⟨f.comp u,hf.comp ?_⟩
  intro x y he
  funext i
  exact ZMod.toAddCircle_injective (2^k) (congrArg Subtype.val (congrFun he i))

/-- A Kummer injection and upper bounds on cyclic powers in its target imply the rank
inequality at every finite level, hence at their infimum. -/
theorem rank_le_corank_of_kummer (M S : Type*) [AddCommGroup M] [AddCommGroup S]
    [Module.Finite ℤ (M ⧸ Submodule.torsion ℤ M)]
    (κ : DyadicCircle ⊗[ℤ] M →ₗ[ℤ] S) (hκ : Function.Injective κ) (bound : ℕ → ℕ)
    (level_bound : ∀ k j : ℕ, ∀ h : (Fin j → ZMod (2^(k+1))) →ₗ[ℤ] S,
      Function.Injective h → j ≤ bound k) : finrank ℤ M ≤ ⨅ k, bound k := by
  apply le_ciInf
  intro k
  obtain ⟨f,hf⟩ := finite_levels M (k+1)
  exact level_bound k _ (κ.comp f) (hκ.comp hf)

end KummerRank
