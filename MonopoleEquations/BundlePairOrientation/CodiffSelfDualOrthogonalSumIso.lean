import MonopoleEquations.BundlePairOrientation.OrthogonalSumSplittingMaps
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace CodiffSelfDualFunctoriality

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V}
  {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]

theorem codiffSelfDualPair_orthogonalSum_isIso (B : LiftedPrincipalBundle P 𝒜) (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) :
    ((B.codiffSelfDualPair κ).orthogonalSum (B.codiffSelfDualPair κ₁)).IsIso (B.codiffSelfDualPair (κ.orthogonalSum κ₁)) (fun _ _ => cotangentTensorSumMap (W := W) (W₁ := W₁))
      (fun _ _ => selfDualComplexSumMap (W := W) (W₁ := W₁)) := by
  refine ⟨⟨fun a => contDiffOn_const, fun a b x hx => ?_⟩, ⟨fun a => contDiffOn_const, fun a b x hx => ?_⟩,
    fun a x hx => ⟨cotangentTensorSumMap_isInvertible, selfDualComplexSumMap_isInvertible⟩, fun a x hx i => selfDualComplexSumMap_comp_orthogonalSumMap_symbol i⟩
  · refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => orthogonalSum_ext ?_ ?_
    · simp [BundlePairWithSymbol.orthogonalSum, LiftedPrincipalBundle.codiffSelfDualPair, LiftedPrincipalBundle.cotangentTensor, TransitionCocycle.orthogonalSum, cotangentTensorMap_apply]
    · simp [BundlePairWithSymbol.orthogonalSum, LiftedPrincipalBundle.codiffSelfDualPair, LiftedPrincipalBundle.cotangentTensor, TransitionCocycle.orthogonalSum, cotangentTensorMap_apply]
  · refine ContinuousLinearMap.ext fun p => orthogonalSum_ext (orthogonalSum_ext ?_ ?_) (PiLp.ext fun a => orthogonalSum_ext ?_ ?_)
    · simp [BundlePairWithSymbol.orthogonalSum, LiftedPrincipalBundle.codiffSelfDualPair, TransitionCocycle.orthogonalSum]
    · simp [BundlePairWithSymbol.orthogonalSum, LiftedPrincipalBundle.codiffSelfDualPair, TransitionCocycle.orthogonalSum]
    · simp [BundlePairWithSymbol.orthogonalSum, LiftedPrincipalBundle.codiffSelfDualPair, LiftedPrincipalBundle.selfDualCocycle, TransitionCocycle.orthogonalSum, selfDualTensorMap_apply]
    · simp [BundlePairWithSymbol.orthogonalSum, LiftedPrincipalBundle.codiffSelfDualPair, LiftedPrincipalBundle.selfDualCocycle, TransitionCocycle.orthogonalSum, selfDualTensorMap_apply]

theorem codiffSelfDualPair_adjoint_orthogonalSum_isIso (B : LiftedPrincipalBundle P 𝒜) (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) :
    ((B.codiffSelfDualPair κ).adjoint.orthogonalSum (B.codiffSelfDualPair κ₁).adjoint).IsIso (B.codiffSelfDualPair (κ.orthogonalSum κ₁)).adjoint (fun _ _ => selfDualComplexSumMap (W := W) (W₁ := W₁))
      (fun _ _ => cotangentTensorSumMap (W := W) (W₁ := W₁)) := by
  have I := codiffSelfDualPair_orthogonalSum_isIso B κ κ₁
  exact ⟨I.isBundleMap_target, I.isBundleMap_source, fun a x hx => (I.isInvertible_apply a x hx).symm, fun a x hx i => cotangentTensorSumMap_comp_orthogonalSumMap_symbolAdjoint i⟩
end CodiffSelfDualFunctoriality
end MonopoleEquations
