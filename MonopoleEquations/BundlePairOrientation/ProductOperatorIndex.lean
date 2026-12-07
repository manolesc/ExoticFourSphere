import MonopoleEquations.BundlePairOrientation.CompletedLevelProduct
open scoped Topology
open Filter
noncomputable section
namespace MonopoleEquations
open InnerProductScale

namespace OrientationSignProduct
variable {S S₁ S' S₁' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S₁] [Module ℝ S₁]
  [AddCommGroup S'] [Module ℝ S'] [AddCommGroup S₁'] [Module ℝ S₁']

theorem finrank_ker_prodMap (P : S →ₗ[ℝ] S') (Q : S₁ →ₗ[ℝ] S₁')
    [FiniteDimensional ℝ (LinearMap.ker P)] [FiniteDimensional ℝ (LinearMap.ker Q)] :
    Module.finrank ℝ (LinearMap.ker (P.prodMap Q)) =
      Module.finrank ℝ (LinearMap.ker P) + Module.finrank ℝ (LinearMap.ker Q) := by
  set f := (LinearMap.ker P).subtype.prodMap (LinearMap.ker Q).subtype with hf
  have hinj : Function.Injective f := fun x y h => by
    simp only [hf, LinearMap.prodMap_apply, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  have h1 : LinearMap.range f = LinearMap.ker (P.prodMap Q) := by
    rw [hf, LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype,
      LinearMap.ker_prodMap]
  rw [← (LinearEquiv.ofEq _ _ h1).finrank_eq, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_prod]

theorem finrank_quotient_range_prodMap (P : S →ₗ[ℝ] S') (Q : S₁ →ₗ[ℝ] S₁')
    [FiniteDimensional ℝ (S' ⧸ LinearMap.range P)] [FiniteDimensional ℝ (S₁' ⧸ LinearMap.range Q)] :
    Module.finrank ℝ ((S' × S₁') ⧸ LinearMap.range (P.prodMap Q)) =
      Module.finrank ℝ (S' ⧸ LinearMap.range P) + Module.finrank ℝ (S₁' ⧸ LinearMap.range Q) := by
  set g := (LinearMap.range P).mkQ.prodMap (LinearMap.range Q).mkQ with hg
  have hsurj : Function.Surjective g := fun y => by
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ y.1
    obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ y.2
    exact ⟨(a, b), by simp [hg, ha, hb]⟩
  have h1 : LinearMap.range (P.prodMap Q) = LinearMap.ker g := by
    rw [hg, LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ, LinearMap.range_prodMap]
  rw [((Submodule.quotEquivOfEq _ _ h1).trans (g.quotKerEquivOfSurjective hsurj)).finrank_eq,
    Module.finrank_prod]

theorem algebraicIndex_prodMap (P : S →ₗ[ℝ] S') (Q : S₁ →ₗ[ℝ] S₁')
    [FiniteDimensional ℝ (LinearMap.ker P)] [FiniteDimensional ℝ (LinearMap.ker Q)]
    [FiniteDimensional ℝ (S' ⧸ LinearMap.range P)] [FiniteDimensional ℝ (S₁' ⧸ LinearMap.range Q)] :
    algebraicIndex (P.prodMap Q) = algebraicIndex P + algebraicIndex Q := by
  unfold algebraicIndex
  rw [finrank_ker_prodMap, finrank_quotient_range_prodMap]
  push_cast
  ring

theorem isFiniteIndex_and_index_comp_equiv (hI : IndexCalculus) {E E' F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [CompleteSpace F'] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (M : E' →L[ℝ] F)
    (hM : IsFiniteIndex M) : IsFiniteIndex ((b : F →L[ℝ] F') ∘L M ∘L (a : E →L[ℝ] E')) ∧
      index ((b : F →L[ℝ] F') ∘L M ∘L (a : E →L[ℝ] E')) = index M := by
  have ha := (hI E E' (a : E →L[ℝ] E')).1 ⟨a, rfl⟩
  have hb := (hI F F' (b : F →L[ℝ] F')).1 ⟨b, rfl⟩
  have h1 := (hI E E' (a : E →L[ℝ] E')).2.2.2.2.1 F M ha.1 hM
  have h2 := (hI E F (M ∘L (a : E →L[ℝ] E'))).2.2.2.2.1 F' (b : F →L[ℝ] F') h1.1 hb.1
  refine ⟨h2.1, ?_⟩
  rw [h2.2, h1.2, ha.2, hb.2]
  ring

theorem inclusion_prod_eq_comp (hE : ContinuousExtensionProperties) (hX : SplittingExtendsToCompletedLevel) (σ : InnerProductScale S) (τ : InnerProductScale S₁) (j k : ℕ)
    (hjk : k ≤ j) : (σ.prod τ).inclusion j k =
      ((completedLevelProdEquiv hE hX σ τ k).symm : σ.CompletedLevel k × τ.CompletedLevel k →L[ℝ] (σ.prod τ).CompletedLevel k) ∘L
        ((σ.inclusion j k).prodMap (τ.inclusion j k)) ∘L
        (completedLevelProdEquiv hE hX σ τ j : (σ.prod τ).CompletedLevel j →L[ℝ] σ.CompletedLevel j × τ.CompletedLevel j) := by
  obtain ⟨-, -, -, -, h5, -⟩ := hE S σ S σ j k
  obtain ⟨-, -, -, -, h5', -⟩ := hE S₁ τ S₁ τ j k
  exact continuousExtension_prod_eq_comp hE hX σ τ σ τ j k LinearMap.id LinearMap.id LinearMap.id (fun u => rfl)
    ⟨1, fun u => by simpa using h5 u hjk⟩ ⟨1, fun u => by simpa using h5' u hjk⟩

end OrientationSignProduct
end MonopoleEquations
