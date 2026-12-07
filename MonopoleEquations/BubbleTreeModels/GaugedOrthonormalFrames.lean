import MonopoleEquations.BubbleTreeModels.GaugedVertexFrames
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover

theorem leftRightMulCLM_star_apply_leftRightMulCLM (hq : ℍ) (hh : ‖hq‖ = 1) (y : RealFourSpace) : leftRightMulCLM (star hq) 1 (leftRightMulCLM hq 1 y) = y := by
  have : star hq * hq = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hh]; simp
  rw [leftRightMulCLM_one_comp_apply, this, leftRightMulCLM_one_one_apply]

theorem isOrthonormalFrameOfSum_gauged_of_basedIsomorphism [Fact ThickeningSpaceGaugeNaturality] [Fact RotateAndReframeInvariance] [Fact TwoChartConnectionProperties] {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
    [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B) {𝒟 : DeformationPath B}
    (hS : StandingHypotheses 𝒟) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) {ε₀ : ℝ} {k : ℕ} (T' : BubbleTree B p.numWords k)
    (hT : T'.IsAdmissible 𝒟 ε₀) (B₂ : B.EquivalentOffFinite) (z₂ : StabilizedConfiguration 𝒜 r s V p.numWords) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (hh : IsBundleIsomorphism T'.bundle.1 B₂.1 h) (hz : z₂.EqOnTargets (T'.configuration.gaugeTransform (T'.bundle.metric 𝒟.metric) h))
    (hz2 : z₂.configuration.matterField ∈ B₂.1.positiveActionCocycle.smoothSections) (vx2 : Fin T'.numVertices → TwoChartConnection r s) (cv : Fin T'.numVertices → GaugeAmbientAlgebra r s) (hq : Fin T'.numVertices → ℍ)
    (u h1 : Fin T'.numVertices → RealFourSpace → GaugeAmbientAlgebra r s) (hcv : ∀ v, cv v ∈ unitary (GaugeAmbientAlgebra r s)) (hhq : ∀ v, ‖hq v‖ = 1)
    (hI : ∀ v, (turnFramingThenRotate (T'.bubble v) (cv v) (hq v)).BasedIsomorphism (vx2 v) (u v) (h1 v)) (hvx2 : ∀ v, (vx2 v).IsSmoothAntiSelfDual) :
    IsOrthonormalFrameOfSum p (B₂.metric 𝒟.metric z₂.time) z₂.configuration vx2 (gaugedChartFrame P h T'.baseComponent) (gaugedVertexFrame P u hq T'.bubbleComponent) := by
  have hP := hS.isAdmissible
  obtain ⟨XN1, XN2, -⟩ := (Fact.out : ThickeningSpaceGaugeNaturality) r s V X P 𝒜 B hB 𝒟 hS p hp T'.bundle B₂ T'.configuration z₂ h hh hT.isSolution.isSmoothConfiguration
    hT.isSolution.matterField_mem_smoothSections hz2 hz
  have ht : z₂.time = T'.configuration.time := hz.1
  have hOt : ∀ v ψ, ψ ∈ (T'.bubble v).chiralAdjointL2Kernel P ↔
      (fun y => P.groupAction (u v y) (ψ (leftRightMulCLM (hq v) 1 y))) ∈ (vx2 v).chiralAdjointL2Kernel P := fun v ψ =>
    mem_chiralAdjointL2Kernel_iff_of_basedIsomorphism hP (T'.bubble v) (hT.bubble_isInstanton v) (cv v) (hcv v) (hq v) (hhq v) (vx2 v) (hvx2 v) (u v) (h1 v) (hI v) ψ
  have hu : ∀ v y, u v y ∈ unitary (GaugeAmbientAlgebra r s) := fun v y => (hI v).isSmoothUnitaryOn_chartZero.mem_unitary y (mem_univ y)
  refine ⟨fun i => ⟨XN1 _ (hT.component_mem i).1, fun v => ?_⟩, fun i j => ?_, fun ξ hξ ψ hψ => ?_⟩
  · rw [gaugedVertexFrame_eq]; exact (hOt v _).1 ((hT.component_mem i).2 v)
  · have hon := hT.componentInner_eq_ite i j
    unfold BubbleTree.componentInner at hon
    rw [← hon]
    have e1 : ThickeningChoice.spinorParameterInner (B₂.metric 𝒟.metric z₂.time) (gaugedChartFrame P h T'.baseComponent i) (gaugedChartFrame P h T'.baseComponent j) =
        ThickeningChoice.spinorParameterInner (T'.bundle.metric 𝒟.metric T'.configuration.time) (T'.baseComponent i) (T'.baseComponent j) := by
      simp only [ThickeningChoice.spinorParameterInner, gaugedChartFrame]
      rw [ht, integral_equivalentOffFinite_metric_eq 𝒟.metric B₂ T'.bundle]
      rw [integral_congr _ _ (fun a x => ⟪(T'.baseComponent i).1 a x, (T'.baseComponent j).1 a x⟫)]
      intro a x hx
      simp only [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx, ThickenedTargetSpace.gaugeTransform]
      exact inner_groupAction_of_mem_unitary hP _ ((hh.1 a).mem_unitary x hx) _ _
    have e2 : ∀ v, ∫ y, ⟪gaugedVertexFrame P u hq T'.bubbleComponent i v y, gaugedVertexFrame P u hq T'.bubbleComponent j v y⟫ =
        ∫ y, ⟪T'.bubbleComponent i v y, T'.bubbleComponent j v y⟫ := by
      intro v
      rw [gaugedVertexFrame_eq, gaugedVertexFrame_eq]
      simp only [inner_groupAction_of_mem_unitary hP _ (hu v _)]
      exact integral_comp_leftRightMulCLM_one (hq v) (hhq v) (fun y => ⟪T'.bubbleComponent i v y, T'.bubbleComponent j v y⟫)
    rw [e1, Finset.sum_congr rfl (fun v _ => e2 v)]
  · obtain ⟨ξ', hξ', rfl⟩ := XN2 ξ hξ
    let ψ' : Fin T'.numVertices → RealFourSpace → V := fun v y =>
      P.groupAction (star (u v (leftRightMulCLM (star (hq v)) 1 y))) (ψ v (leftRightMulCLM (star (hq v)) 1 y))
    have hψψ : ∀ v y, ψ v y = P.groupAction (u v y) (ψ' v (leftRightMulCLM (hq v) 1 y)) := by
      intro v y
      simp only [ψ', leftRightMulCLM_star_apply_leftRightMulCLM _ (hhq v)]
      rw [groupAction_groupAction_star hP _ (hu v y)]
    have hψ' : ∀ v, ψ' v ∈ (T'.bubble v).chiralAdjointL2Kernel P := by
      intro v
      rw [hOt v]
      have : (fun y => P.groupAction (u v y) (ψ' v (leftRightMulCLM (hq v) 1 y))) = ψ v := by
        funext y; exact (hψψ v y).symm
      rw [this]; exact hψ v
    obtain ⟨c, hc1, hc2⟩ := hT.exists_eq_sum_components ξ' hξ' ψ' hψ'
    refine ⟨c, ?_, fun v => ?_⟩
    · rw [hc1]; exact cut_gauge_sum_smul_eq_sum_gaugedChartFrame P h T'.baseComponent c
    · funext y
      rw [hψψ, hc2 v]
      simp only [gaugedVertexFrame_eq, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]

end BubbleTreeCover
end MonopoleEquations
