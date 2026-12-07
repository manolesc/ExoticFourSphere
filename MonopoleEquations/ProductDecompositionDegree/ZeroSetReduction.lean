import MonopoleEquations.ProductDecompositionDegree.ReducedPerturbedSystem
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ZeroSetReduction

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

set_option maxHeartbeats 1600000 in
theorem zeroSet_mem_reduced_and_passive_small [Fact RealizationPerturbationAdmissible] [Fact OrientedCompletionRealizationZeroSet] [Fact ExistsContinuousBlockNorms] [Fact InterpolationSolutionsRescaleAndRestrict] [Fact WeightedSolutionRescalesToUnweighted] [Fact LevelCompletionGaugeRegularity]
    [Fact ScaledSystemValid] [Fact GeometricIrreducibleIff] [Fact ComponentActionSplits] [Fact ComponentComplexEquivariant] [ConnectedSpace X] (S : CoupledTheoryData r s s₁ V V₁ W 𝒜)
    (hS : S.IsAdmissible) (Y : S.CompletedSpaceSplitting) (hY : Y.IsCompatible) (D : Y.ComponentData) (hD : Y.IsCompatibleData D)
    (z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) (hz : (S.time, z) ∈ Y.productGaugeSystem.zeroSet) :
    z.1 ∈ D.zeroNeighborhood ∧ (S.reducedTime, z.1) ∈ (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).domain ∧ D.spinorInner z.2.2 z.2.2 < D.profileBound := by
  have hE := (Fact.out : OrientedCompletionRealizationZeroSet) X 𝒜 r s V S.jointRepresentation hS.isSplitWithCircleFactor.isQuaternionicUnitary.1 S.bundle S.path S.extension S.timeSet S.realization hS.extension_isAdmissible
  have hvE : (CoupledTheoryData.CompletedSpaceSplitting.jointGaugeSystem S).IsAdmissible := hE.1.isAdmissible
  have hx : (S.time, Y.configEquiv.symm z) ∈ (CoupledTheoryData.CompletedSpaceSplitting.jointGaugeSystem S).zeroSet := by
    refine ⟨hz.1, ?_⟩
    have h2 : (Y.equationEquiv.prodCongr (.refl ℝ (RealCoordinateSpace 1))) ((CoupledTheoryData.CompletedSpaceSplitting.jointGaugeSystem S).fieldEquation S.time (Y.configEquiv.symm z)) = 0 := hz.2
    exact (ContinuousLinearEquiv.map_eq_zero_iff _).1 h2
  obtain ⟨γ, u, hγ⟩ := hE.2.2.1 _ hx
  have e0 : (CoupledTheoryData.CompletedSpaceSplitting.jointGaugeSystem S).action S.time γ (Y.configEquiv.symm z) = S.configScale.toCompletedLevel (7 + 1) u := hγ
  have hxu := mem_zeroSet_action _ hvE _ _ γ hx
  rw [e0] at hxu
  obtain ⟨hO1, hΩ1, hip⟩ := splitting_apply_mem_of_smooth_mem_zeroSet S hS Y hY D hD u hxu
  have e : Y.productGaugeSystem.action S.time γ z = Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u) := by
    show Y.configEquiv ((CoupledTheoryData.CompletedSpaceSplitting.jointGaugeSystem S).action S.time γ (Y.configEquiv.symm z)) = _
    rw [e0]
  have hact := ((Fact.out : ComponentActionSplits) X 𝒜 ‹_› r s s₁ V V₁ W S hS Y hY D hD).1 γ z
  rw [e] at hact
  rw [hact] at hO1 hΩ1 hip
  have hv₁ := reducedPerturbedSystem_valid S hS
  have hCx := (Fact.out : ComponentComplexEquivariant) X 𝒜 ‹_› r s s₁ V V₁ W S hS Y hY D hD
  refine ⟨?_, ?_, ?_⟩
  · rw [← action_inv_action _ hv₁ S.reducedTime z.1 (D.groupProjection γ)]; exact hCx.2.2 _ _ hO1
  · rw [← action_inv_action _ hv₁ S.reducedTime z.1 (D.groupProjection γ)]; exact hv₁.act_mem_domain _ _ _ hΩ1
  · rw [← (hCx.1 γ).2.2]; exact hip

end ZeroSetReduction

theorem zeroSet_reducesToSubsystem [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] [Fact OrientedCompletionRealizationZeroSet] [Fact ExistsContinuousBlockNorms] [Fact InterpolationSolutionsRescaleAndRestrict]
    [Fact WeightedSolutionRescalesToUnweighted] [Fact LevelCompletionGaugeRegularity] [Fact ScaledSystemValid] [Fact GeometricIrreducibleIff] [Fact ComponentActionSplits] [Fact ComponentComplexEquivariant] : ForallZeroCondition := by
  intro X _ _ _ _ _ _ _ 𝒜 _ r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY D hD
  exact ⟨fun y hy => ZeroSetReduction.mem_zeroNeighborhood_of_mem_zeroSet S hS Y D hD
      ((Fact.out : ComponentComplexEquivariant) X 𝒜 ‹_› r s s₁ V V₁ W S hS Y hY D hD).2 y hy,
    fun z hz => ZeroSetReduction.zeroSet_mem_reduced_and_passive_small S hS Y hY D hD z hz⟩

instance instFactRealizationZeroLocus
    [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] [Fact OrientedCompletionRealizationZeroSet] [Fact ExistsContinuousBlockNorms] [Fact InterpolationSolutionsRescaleAndRestrict]
    [Fact WeightedSolutionRescalesToUnweighted] [Fact LevelCompletionGaugeRegularity] [Fact ScaledSystemValid] [Fact GeometricIrreducibleIff] [Fact ComponentActionSplits] [Fact ComponentComplexEquivariant] : Fact ForallZeroCondition :=
  ⟨zeroSet_reducesToSubsystem⟩

end MonopoleEquations
