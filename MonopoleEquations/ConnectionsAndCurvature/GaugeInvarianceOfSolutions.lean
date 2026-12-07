import MonopoleEquations.ConnectionsAndCurvature.GaugeTransformationGroup
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformation

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isSolution_gaugeTransform [Fact AtlasPropertiesHold] [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance] (hP : P.IsQuaternionicUnitary)
    (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {η : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))}
    {c : Configuration 𝒜 r s V} (hg : B.IsGaugeTransformation g) (hc : M.IsSolution t η c) :
    M.IsSolution t (fun a x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g a x)) (η a x)) (M.applyGauge g c) := by
  refine ⟨isSmoothConfiguration_gaugeTransform hP M hg hc.isSmoothConfiguration, fun a => ?_⟩
  have hT := isTransition_gauge (M.frame_isSmoothOn a) (hg.smooth a) (hg.mem_unitary a)
  refine (Fact.out (p := FieldEquationTransitionCovariance)).isSolutionOn_transition hP hT (hc.isSolutionOn a) (fun x _ => ?_) (fun x _ => ?_) (fun x _ => rfl)
  · rw [transitionPotential_gauge_eq_gaugeTransform (M.frame_isSmoothOn a) (hg.smooth a) (hg.mem_unitary a)]; rfl
  · show P.groupAction (g a x) (c.matterField a x) = P.positiveAction ((1 : ℍ), (1 : ℍ), g a x) (c.matterField a x)
    rw [positiveAction_gauge hP]

theorem isSolution_zero_of_isGaugeEquivalent [Fact AtlasPropertiesHold] [Fact HasSmoothOperations] [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance]
    (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ} {c c' : Configuration 𝒜 r s V} (hc : M.IsSolution t 0 c)
    (h : M.IsGaugeEquivalent c c') : M.IsSolution t 0 c' := by
  obtain ⟨g, hg, hA, hΦ⟩ := h
  exact ((Fact.out (p := HasSmoothOperations)) M t hP).isSolution_congr (isSolution_gaugeTransform hP M hg hc) (fun a x _ => by simp) hA hΦ

theorem norm_iteratedCovariantDeriv_spinor_gaugeTransform [Fact AtlasPropertiesHold] [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact LeftRightMulIsDoubleCover] [Fact ParallelMapProperties]
    [Fact GaugeConnectionIdentities] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {c : Configuration 𝒜 r s V}
    (hg : B.IsGaugeTransformation g) (hc : M.IsSmoothConfiguration c) (k : ℕ) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    ‖iteratedCovariantDerivTensor (M.frame a) (P.positiveSpinorConnection (M.frame a) ((M.applyGauge g c).potential a)) k ((M.applyGauge g c).matterField a) x‖ =
      ‖iteratedCovariantDerivTensor (M.frame a) (P.positiveSpinorConnection (M.frame a) (c.potential a)) k (c.matterField a) x‖ := by
  have hpar := (isParallel_gaugeTransform hP (M.frame_isSmoothOn a) (hg.smooth a) (hg.mem_unitary a) (c.potential a)).1
  have hΓ := ((Fact.out (p := GaugeConnectionIdentities)).connections_isMetricOn hP (M.frame_isSmoothOn a) (hc.isConnection.smooth a)).2.1.contDiffOn
  have hu : ∀ y ∈ 𝒜.chartTarget a, ∀ v, ‖P.groupAction (g a y) v‖ = ‖v‖ := fun y hy v =>
    hP.norm_groupAction (hg.mem_unitary a y hy) v
  exact norm_iteratedCovariantDeriv_of_isParallel (M.frame_isSmoothOn a) hΓ hpar (hc.isSmoothSection.1 a) hu hx k

theorem fieldStrength_gaugeTransform_and_chargeDensity [Fact ConnectionTransitionCovariance] [Fact LeftRightMulIsDoubleCover] [Fact FieldEquationTransitionCovariance] (M : CompatibleMetric B) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    {A : Fin 𝒜.numCharts → GaugePotential r s} (hg : B.IsGaugeTransformation g) (hA : M.IsConnection A) (a : Fin 𝒜.numCharts) (y : RealFourSpace)
    (hy : y ∈ 𝒜.chartTarget a) :
    fieldStrength (M.frame a) (gaugeTransform (M.frame a) (g a) (A a)) y =
      pullbackTensorMap 1 (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g a y))) (fieldStrength (M.frame a) (A a) y) ∧
    ∀ f, topologicalChargeDensity f (fieldStrength (M.frame a) (gaugeTransform (M.frame a) (g a) (A a)) y) = topologicalChargeDensity f (fieldStrength (M.frame a) (A a) y) := by
  have h := (Fact.out (p := FieldEquationTransitionCovariance)).fieldStrength_transition (isTransition_gauge (M.frame_isSmoothOn a) (hg.smooth a) (hg.mem_unitary a))
    (hA.smooth a) (A := gaugeTransform (M.frame a) (g a) (A a))
    (fun z _ => by rw [transitionPotential_gauge_eq_gaugeTransform (M.frame_isSmoothOn a) (hg.smooth a) (hg.mem_unitary a)]) y hy
  rw [frameMap_gauge_eq_one] at h
  exact ⟨h.1, h.2.2.2.1⟩

theorem norm_iteratedCovariantDeriv_fieldStrength_gaugeTransform [Fact AtlasPropertiesHold] [Fact ConnectionTransitionCovariance] [Fact LeftRightMulIsDoubleCover] [Fact ParallelMapProperties] [Fact GaugeConnectionIdentities]
    [Fact FieldEquationTransitionCovariance] [Fact LocalIsometryNaturality] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    {A : Fin 𝒜.numCharts → GaugePotential r s} (hg : B.IsGaugeTransformation g) (hA : M.IsConnection A) (k : ℕ) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) :
    ‖iteratedCovariantDerivTensor (M.frame a) (((adjointConnection (gaugeTransform (M.frame a) (g a) (A a))).cotangentTensor (M.frame a)).cotangentTensor (M.frame a)) k
        (fieldStrength (M.frame a) (gaugeTransform (M.frame a) (g a) (A a))) x‖ =
      ‖iteratedCovariantDerivTensor (M.frame a) (((adjointConnection (A a)).cotangentTensor (M.frame a)).cotangentTensor (M.frame a)) k (fieldStrength (M.frame a) (A a)) x‖ := by
  have he := M.frame_isSmoothOn a
  have hAt := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have PA := Fact.out (p := ParallelMapProperties)
  have hpar := (isParallel_gaugeTransform hP he (hg.smooth a) (hg.mem_unitary a) (A a)).2
  have hpar2 := (PA.isParallel_cotangentTensorMap (hAt.isOpen_chartTarget a) (PA.isParallel_cotangentTensorMap (hAt.isOpen_chartTarget a) hpar).1).1
  have hsm := (Fact.out (p := GaugeConnectionIdentities)).adjointConnection_isMetricOn_and_curvature he (hA.smooth a)
  have hΓ : ContDiffOn ℝ ∞ (((adjointConnection (A a)).cotangentTensor (M.frame a)).cotangentTensor (M.frame a)) (𝒜.chartTarget a) :=
    contDiffOn_cotangentTensor he (contDiffOn_cotangentTensor he hsm.1.contDiffOn)
  have hev : fieldStrength (M.frame a) (gaugeTransform (M.frame a) (g a) (A a)) =ᶠ[𝓝 x]
      fun y => pullbackTensorMap 1 (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g a y))) (fieldStrength (M.frame a) (A a) y) := by
    filter_upwards [(hAt.isOpen_chartTarget a).mem_nhds hx] with y hy using (fieldStrength_gaugeTransform_and_chargeDensity M hg hA a y hy).1
  rw [(iteratedCovariantDeriv_congr hev k).eq_of_nhds]
  have hiso := Fact.out (p := LocalIsometryNaturality)
  have hκ : ∀ y ∈ 𝒜.chartTarget a, ∀ v, ‖pullbackTensorMap 1 (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g a y))) v‖ = ‖v‖ := fun y hy v =>
    (hiso.norm_cotangentTensorMap (fun _ => by simp) (hiso.norm_cotangentTensorMap (fun _ => by simp)
      (InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (hg.mem_unitary a y hy))).1).1 v
  exact norm_iteratedCovariantDeriv_of_isParallel he hΓ hpar2 hsm.2.1 hκ hx k

end
end GaugeTransformation

open GaugeTransformation in
theorem hasGaugeActionLaws [Fact AtlasPropertiesHold] [Fact HasSmoothOperations] [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws]
    [Fact ParallelMapProperties] [Fact FieldEquationTransitionCovariance] [Fact GaugeConnectionIdentities] [Fact LeftRightMulIsDoubleCover] [Fact LocalIsometryNaturality] : HasGaugeActionLaws := by
  intro X _ _ _ _ _ r s V _ _ _ P 𝒜 B M t hP
  exact
    { isGaugeTransformation_one := isGaugeTransformation_one
      isGaugeTransformation_mul := isGaugeTransformation_mul
      isGaugeTransformation_star := isGaugeTransformation_star
      isGaugeTransformation_exp := isGaugeTransformation_exp
      gaugeTransform_one := gaugeConfiguration_one hP M
      gaugeTransform_mul := gaugeAction_mul hP M
      isGaugeEquivalent_equivalence := isGaugeEquivalent_equivalence hP M
      isConnection_gaugeTransform := isConnection_gaugeTransform hP M
      isSmoothConfiguration_gaugeTransform := isSmoothConfiguration_gaugeTransform hP M
      isSolution_applyGauge := isSolution_gaugeTransform hP M
      isSolution_zero_of_isGaugeEquivalent := isSolution_zero_of_isGaugeEquivalent hP M
      norm_iteratedCovariantDeriv_matterField := norm_iteratedCovariantDeriv_spinor_gaugeTransform hP M
      norm_iteratedCovariantDeriv_fieldStrength := norm_iteratedCovariantDeriv_fieldStrength_gaugeTransform hP M
      curvatureDensity_gaugeTransform_eq := fun hg hA f a x hx => (fieldStrength_gaugeTransform_and_chargeDensity M hg hA a x hx).2 f }

instance instFactHasGaugeActionLaws
    [Fact AtlasPropertiesHold] [Fact HasSmoothOperations] [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact ParallelMapProperties]
    [Fact FieldEquationTransitionCovariance] [Fact GaugeConnectionIdentities] [Fact LeftRightMulIsDoubleCover] [Fact LocalIsometryNaturality] : Fact HasGaugeActionLaws := ⟨hasGaugeActionLaws⟩

end MonopoleEquations
