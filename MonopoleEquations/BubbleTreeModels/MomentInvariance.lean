import MonopoleEquations.BubbleTreeModels.RadialGaugeCorrespondence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeSimilarityInvariance
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} {𝒟 : DeformationPath B} {ε₀ : ℝ} {T T' : BubbleTree B p.numWords k}
  {β : Fin T.numVertices ≃ Fin T'.numVertices} {h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : Fin T.numVertices → RealFourSpace × ℝ × ℍ} {u : Fin T.numVertices → RealFourSpace → GaugeAmbientAlgebra r s}

theorem integral_congr {G G' : OrthonormalFrameMetric 𝒜} (he : G.frame = G'.frame) {f f' : 𝒜.LocalFamily ℝ} (hf : 𝒜.EqOnTargets f f') :
    G.integral f = G'.integral f' := by
  have h1 : G.frameVolumeMeasure = G'.frameVolumeMeasure := by unfold OrthonormalFrameMetric.frameVolumeMeasure; rw [he]
  have h2 : 𝒜.globalize f = 𝒜.globalize f' :=
    funext fun q => hf (𝒜.chartIndex q) ((𝒜.chart _).map_source (𝒜.exists_mem_chart_source q).choose_spec)
  unfold OrthonormalFrameMetric.integral
  rw [h1, h2]

theorem spinorParameterInner_congr {B' : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B} {M' : CompatibleMetric B'} (he : M.frame = M'.frame) {N : ℕ} {ξ η ξ' η' : ThickenedTargetSpace 𝒜 V N}
    (h1 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ⟪ξ.1 a x, η.1 a x⟫ = ⟪ξ'.1 a x, η'.1 a x⟫) (h2 : ξ.2 = ξ'.2)
    (h3 : η.2 = η'.2) : ThickeningChoice.spinorParameterInner M ξ η = ThickeningChoice.spinorParameterInner M' ξ' η' := by
  unfold ThickeningChoice.spinorParameterInner
  rw [h2, h3, integral_congr (G := M.frameGeometry) (G' := M'.frameGeometry) he h1]

namespace IsomorphicTreesHypotheses
variable [FiniteDimensional ℝ V] [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact SegmentTransportProperties]
  [Fact SegmentParallelTransportProperties] [Fact TwoChartConnectionProperties]
variable (H : IsomorphicTreesHypotheses 𝒟 ε₀ T T' β h w u)
include H

theorem integral_weight_smul_moments_eq (C : ChartCutoffs 𝒜) (Ha : InvariantProbabilityMeasures r s) (α : MomentFunctionalIndex 𝒜 r s V p.numWords) (as : Fin α.shape.numNodes → Option (Fin T.numVertices)) :
    ∫ θ, T.weight 𝒟.metric C ε₀ α as θ • FrameSamples.moments α.momentOrder (T.samples 𝒟.metric C α as θ) ∂(α.shape.parameterMeasure Ha) =
      ∫ θ, T'.weight 𝒟.metric C ε₀ α (mapAssignment β as) θ • FrameSamples.moments α.momentOrder (T'.samples 𝒟.metric C α (mapAssignment β as) θ) ∂(α.shape.parameterMeasure Ha) := by
  by_cases hS : ∀ i, BasePointMemChartSource T (α.shape.chartIndex i) (as i)
  · have I := fun i => H.isGaugeSimilarOn_localModel C (hS i)
    refine integral_parameterMeasure_eq_of_correspond Ha α.shape h H.isIsomorphism.isBundleIsomorphism.1 _ _ _ _ (fun i => (I i).isOpen) (fun i => (I i).isSimilarityParameter) (fun i => (I i).norm_rotation_eq_one)
      (fun i => (I i).isSmoothUnitaryOn) _ _ fun θ θ' h0 hN => ?_
    have R : TreeParameterRelation T T' β h w u α.shape as θ θ' := ⟨α.well_formed.1, hS, h0, hN⟩
    have e := H.weightDensity_eq_prod_pow_mul C R
    rw [smul_smul, BubbleTree.weight, BubbleTree.weight, ← mul_assoc, ← e]
    by_cases hw : T.weightDensity 𝒟.metric C α.shape as θ ε₀ = 0
    · simp only [hw, zero_mul, zero_smul]
    simp only [BubbleTree.samples, H.evalSampleFunctional_mapAssignment C R hw, H.coordinate_mapAssignment C R hw _ (α.well_formed.2.1 _)]
  · have h1 : ∀ θ, T.weightDensity 𝒟.metric C α.shape as θ ε₀ = 0 := fun θ => by
      by_contra hw
      exact hS (basePointMemChartSource_of_weightDensity_ne_zero hw)
    have h2 : ∀ θ, T'.weightDensity 𝒟.metric C α.shape (mapAssignment β as) θ ε₀ = 0 := fun θ => by
      by_contra hw
      refine hS fun i v hv => ?_
      rw [← (H.isIsomorphism.basePoint_chartIndex_spinFrame_eq v).1]
      exact basePointMemChartSource_of_weightDensity_ne_zero hw i (β v) (by simp [mapAssignment, hv])
    simp only [BubbleTree.weight, h1, h2, zero_mul, zero_smul]

theorem momentFunctional_eq (C : ChartCutoffs 𝒜) (Ha : InvariantProbabilityMeasures r s) (α : MomentFunctionalIndex 𝒜 r s V p.numWords) :
    T.momentFunctional 𝒟.metric C Ha ε₀ α = T'.momentFunctional 𝒟.metric C Ha ε₀ α :=
  Fintype.sum_equiv (Equiv.piCongrRight fun _ => β.optionCongr) _ _ fun as => H.integral_weight_smul_moments_eq C Ha α as

theorem stabilizedSectionCoords_eq : T.stabilizedSectionCoords 𝒟.metric = T'.stabilizedSectionCoords 𝒟.metric := by
  ext i
  have F := H.framesCorrespond i
  have z := H.isIsomorphism.configuration_eqOnTargets_gaugeTransform
  have e1 : T.configuration.spinorParameter = T'.configuration.spinorParameter := z.2.2.2.1
  have e2 : T.configuration.curvatureParameter = T'.configuration.curvatureParameter := z.2.2.2.2
  have e3 : (T.bundle.metric 𝒟.metric T.configuration.time).frame = (𝒟.metric T'.configuration.time).frame := by rw [H.configuration_time_eq]; rfl
  have e4 : (T'.bundle.metric 𝒟.metric T'.configuration.time).frame = (𝒟.metric T'.configuration.time).frame := rfl
  refine spinorParameterInner_congr (e3.trans e4.symm) (fun a x hx => ?_) (Prod.ext e1 e2) F.2.1
  have hu := H.isIsomorphism.isBundleIsomorphism.1 a
  have hD := chiralOperator_gaugeTransform H.standingHypotheses.isAdmissible ((𝒟.metric _).frame_isSmoothOn a) (H.isAdmissible_right.isSolution.isSmoothConfiguration.isConnection.smooth a) hu (H.potential_eqOn_gaugeTransform a)
    (H.isAdmissible_right.isSolution.isSmoothConfiguration.isSmoothSection.1 a) (fun x hx => z.2.2.1 a hx) hx
  have hF : (T.baseComponent i).1 a x = P.groupAction (h a x) ((T'.baseComponent i).1 a x) := F.1 a hx
  simp only [StabilizedConfiguration.stabilizedSection, FiniteAtlas.indicatorTarget, indicator_of_mem hx]
  rw [e3, e4, hD, hF, H.standingHypotheses.isAdmissible.inner_groupAction_left, ← mul_apply_eq_comp, ← H.standingHypotheses.isAdmissible.groupAction_mul,
    (Unitary.mem_iff.1 (hu.mem_unitary _ hx)).1, H.standingHypotheses.isAdmissible.groupAction_one]
  rfl
end IsomorphicTreesHypotheses
end GaugeSimilarityInvariance

theorem momentFunctionalIsoInvariance [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact SegmentTransportProperties]
    [Fact SegmentParallelTransportProperties] [Fact TwoChartConnectionProperties] : MomentFunctionalIsoInvariance := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B _ 𝒟 S p ε₀ k C Ha _ T T' β h w u ok adm' I F
  have H : GaugeSimilarityInvariance.IsomorphicTreesHypotheses 𝒟 ε₀ T T' β h w u := ⟨S, ok, adm', I, F⟩
  exact ⟨H.stabilizedSectionCoords_eq, H.momentFunctional_eq C Ha⟩

instance instFactMomentInvariance
    [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact SegmentTransportProperties]
    [Fact SegmentParallelTransportProperties] [Fact TwoChartConnectionProperties] : Fact MomentFunctionalIsoInvariance := ⟨momentFunctionalIsoInvariance⟩

end MonopoleEquations
