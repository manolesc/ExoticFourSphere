import MonopoleEquations.ProductDecompositionDegree.ProductGaugeInfinitesimalAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InfinitesimalActionAdjoint

variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem include_restrict_add_circleFactorCoord_smul_basis (hPA : PassiveBlockFibreAlgebra) {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} (hS : S.IsAdmissible) (η : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.extendByZero S.factorMap (InfinitesimalGaugeAlgebra.restrict S.factorMap η) + InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor η • InfinitesimalGaugeAlgebra.basisVector (.inr S.circleFactor) = η :=
  (hPA r s s₁ V V₁ W S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor hS.isSplitWithCircleFactor).2.2.1 η

theorem inner_include_eq_inner_restrict (hPA : PassiveBlockFibreAlgebra) {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} (hS : S.IsAdmissible) (ξ : InfinitesimalGaugeAlgebra r s₁) (η : InfinitesimalGaugeAlgebra r s) :
    ⟪InfinitesimalGaugeAlgebra.extendByZero S.factorMap ξ, η⟫ = ⟪ξ, InfinitesimalGaugeAlgebra.restrict S.factorMap η⟫ :=
  ((hPA r s s₁ V V₁ W S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor hS.isSplitWithCircleFactor).1 ξ).2.2 η

theorem inner_restrict_eq_inner_of_circleFactorCoord_eq_zero (hPA : PassiveBlockFibreAlgebra) {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} (hS : S.IsAdmissible) (z₁ z₃ : InfinitesimalGaugeAlgebra r s) (ξ' v : InfinitesimalGaugeAlgebra r s₁)
    (h1 : InfinitesimalGaugeAlgebra.restrict S.factorMap z₁ = ξ') (h1' : InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor z₁ = 0) (h3 : InfinitesimalGaugeAlgebra.restrict S.factorMap z₃ = v) : ⟪v, ξ'⟫ = ⟪z₃, z₁⟫ := by
  have e : z₁ = InfinitesimalGaugeAlgebra.extendByZero S.factorMap ξ' := by rw [← include_restrict_add_circleFactorCoord_smul_basis hPA hS z₁, h1, h1']; simp
  rw [e, real_inner_comm (InfinitesimalGaugeAlgebra.extendByZero S.factorMap ξ') z₃, inner_include_eq_inner_restrict hPA hS, h3]
  exact real_inner_comm _ _

theorem inner_circleFactorCoord_eq_inner_of_restrict_eq_zero (hPA : PassiveBlockFibreAlgebra) {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} (hS : S.IsAdmissible) (z₂ z₃ : InfinitesimalGaugeAlgebra r s) (f v₂ : ℝ)
    (h2 : InfinitesimalGaugeAlgebra.restrict S.factorMap z₂ = 0) (h2' : InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor z₂ = f) (h3 : InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor z₃ = v₂) : ⟪v₂, f⟫ = ⟪z₃, z₂⟫ := by
  have e : z₂ = f • InfinitesimalGaugeAlgebra.basisVector (.inr S.circleFactor) := by rw [← include_restrict_add_circleFactorCoord_smul_basis hPA hS z₂, h2, h2']; simp
  rw [e, inner_smul_right, inner_basisVector, ← unitaryCoord_apply, h3]
  simp

theorem inner_passiveAction_eq_neg_inner_of_eq_neg_moment (hPA : PassiveBlockFibreAlgebra) {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} (hS : S.IsAdmissible) (z₃ ζ : InfinitesimalGaugeAlgebra r s) (φ x' : W)
    (h3 : InfinitesimalGaugeAlgebra.restrict S.factorMap z₃ = -InfinitesimalGaugeAlgebra.restrict S.factorMap (S.passiveRep.infinitesimalActionDual φ x')) (h3' : InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor z₃ = -InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor (S.passiveRep.infinitesimalActionDual φ x')) :
    ⟪x', S.passiveRep.infinitesimalAction ζ φ⟫ = -⟪z₃, ζ⟫ := by
  have e : z₃ = -S.passiveRep.infinitesimalActionDual φ x' := by
    rw [← include_restrict_add_circleFactorCoord_smul_basis hPA hS z₃, h3, h3', map_neg, neg_smul, ← neg_add, include_restrict_add_circleFactorCoord_smul_basis hPA hS]
  rw [e, inner_neg_left, neg_neg, inner_momentMap]
  exact real_inner_comm _ _

set_option maxHeartbeats 1600000 in
theorem exists_passiveComponent_infinitesimalAction_apply (hGD : GeometricSystemCorrespondence) (hPA : PassiveBlockFibreAlgebra) {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} (hS : S.IsAdmissible)
    {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) (w : S.bundle.configCocycle.smoothSections) (ζ : S.bundle.adjointCocycle.smoothSections) :
    ∃ s s₂ : S.passiveBundle.positiveActionCocycle.smoothSections, (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) w)).2.2 = Y.passivePositiveScale.toCompletedLevel (7 + 1) s ∧
      (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) (S.realization.scaledSystem.infinitesimalAction S.time w ζ))).2.2 = Y.passivePositiveScale.toCompletedLevel (7 + 1) s₂ ∧
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, s₂.1 a x = S.passiveRep.infinitesimalAction (ζ.1 a x) (s.1 a x) := by
  have hP : S.jointRepresentation.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  obtain ⟨φ₁, hs, es⟩ := hY.configEquiv_passive_extends w
  obtain ⟨φ₂, hs₂, es₂⟩ := hY.configEquiv_passive_extends (S.realization.scaledSystem.infinitesimalAction S.time w ζ)
  dsimp only at hs hs₂ es es₂
  refine ⟨φ₁, φ₂, es, es₂, fun a x hx => ?_⟩
  rw [hs₂ a hx, hs a hx]
  beta_reduce
  have hd := (hGD X 𝒜 r s V S.jointRepresentation hP S.bundle S.path S.realization.scaledSystem S.realization.isGeometric S.time).2.2.2.2.2.2 w a x hx
  rw [hd.2.2 ζ]
  exact ((hPA r s s₁ V V₁ W S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor hS.isSplitWithCircleFactor).2.2.2.2.2.2.1 _ _).2
end InfinitesimalActionAdjoint
end MonopoleEquations
