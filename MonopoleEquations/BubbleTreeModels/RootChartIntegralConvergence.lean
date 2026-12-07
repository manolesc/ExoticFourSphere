import MonopoleEquations.BubbleTreeModels.AtomsInChart
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem tendsto_integral_rootChart_of_tendstoBubbleTree [Fact TendstoIntegralOfContinuousConvergence] [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact IntegralPropertiesHold] (h𝒜 : 𝒜.IsAdmissible)
    (hP : P.IsQuaternionicUnitary) (hst : 𝒜.HasConvexCharts) {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V}
    {ε₀ : ℝ} {k : ℕ} {ι : Type} {l : Ultrafilter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}
    {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
    {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}
    (hAC : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (C : ChartCutoffs 𝒜)
    (a : Fin 𝒜.numCharts) (j : Fin k)
    {y : ι → RealFourSpace} {y₀ : RealFourSpace} (hy₀ : y₀ ∈ 𝒜.chartTarget a) (hy₀F : y₀ ∉ T.atoms a none) (hy : Tendsto y l (𝓝 y₀))
    {gg : ι → GaugeAmbientAlgebra r s} {g₀ : GaugeAmbientAlgebra r s} (hgu : ∀ n, gg n ∈ unitary (GaugeAmbientAlgebra r s)) (hg₀ : g₀ ∈ unitary (GaugeAmbientAlgebra r s))
    (hg : Tendsto (fun n => g n a (y n) * gg n) l (𝓝 g₀))
    {b : ι → RealFourSpace} {b₀ : RealFourSpace} (hb : Tendsto b l (𝓝 b₀)) {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace}
    (hL₀ : L₀.IsInvertible) (hL : Tendsto L l (𝓝 L₀)) {c : ι → ℝ} {c₀ : ℝ} (hc : Tendsto c l (𝓝 c₀))
    {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (v : V) :
    Tendsto (fun n => ∫ w, φ w * (c n * C.outerCutoff a (b n + L n w) *
      ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a)) (y n) (b n + L n w) * gg n))
        ((χ n j).1 a (b n + L n w))⟫)) l
      (𝓝 (∫ w, φ w * (c₀ * C.outerCutoff a (b₀ + L₀ w) *
      ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential ((𝒟.metric T.configuration.time).frame a) (T.configuration.configuration.potential a)) y₀ (b₀ + L₀ w) * g₀))
        ((T.baseComponent j).1 a (b₀ + L₀ w))⟫))) := by
  have hTC := hAC.tendsto_changeCharts a
  have hR := hTC.tendsto_base
  have hU : IsOpen (𝒜.chartTarget a) := h𝒜.isOpen_chartTarget a
  have hUO := restrictedChartTarget_compl_eq_sdiff_atomsInChart a S
  obtain ⟨D, Vb, hD, hVb, -, hest⟩ := ChartCutoffEstimates.exists_bound_integral_sq_cutoff_mul_norm_sq (V := V) h𝒜 𝒟 C a (|T.configuration.time| + 1)
  have ht : Tendsto (fun n => (z n).time) l (𝓝 T.configuration.time) := hR.tendsto_time
  have htR : ∀ᶠ n in (l : Filter ι), |(z n).time| ≤ |T.configuration.time| + 1 := by
    have := (continuous_abs.tendsto _).comp ht
    exact (this.eventually (gt_mem_nhds (by linarith : |T.configuration.time| < |T.configuration.time| + 1))).mono fun n hn => hn.le
  have hTn : ∀ᶠ n in (l : Filter ι), (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).IsAdmissible 𝒟 ε₀ := hAC.eventually_trivialTree_isAdmissible
  have hL2 : ∀ᶠ n in (l : Filter ι), ∫ x, C.outerCutoff a x ^ 2 * ‖(χ n j).1 a x‖ ^ 2 ≤ D := by
    filter_upwards [htR, hTn] with n hn hT
    have hip := ChartCutoffEstimates.baseComponent_norm_sq_le_one 𝒟 _ hT j
    have hχs : (χ n j).1 ∈ B.negativeActionCocycle.smoothSections := (hT.component_mem j).1.1
    exact (hest ((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).bundle.metric 𝒟.metric (z n).time).frameGeometry (z n).time hn rfl (χ n j).1
      ((hχs.1.1 a).continuousOn) (ChartCutoffEstimates.isContinuous_inner_self_of_mem_smoothSections hP hχs) hip.1).2
  have hL2₀ : ∫ x, C.outerCutoff a x ^ 2 * ‖(T.baseComponent j).1 a x‖ ^ 2 ≤ D := by
    have hip := ChartCutoffEstimates.baseComponent_norm_sq_le_one 𝒟 T hAC.tree_isAdmissible j
    have hχs : (T.baseComponent j).1 ∈ T.bundle.1.negativeActionCocycle.smoothSections := (hAC.tree_isAdmissible.component_mem j).1.1
    exact (hest (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry T.configuration.time (by linarith) rfl (T.baseComponent j).1
      ((hχs.1.1 a).continuousOn) (ChartCutoffEstimates.isContinuous_inner_self_of_mem_smoothSections hP hχs) hip.1).2
  have hχ := (hTC.tendsto_base_sections j).1 a
  rw [hUO] at hχ
  have hunit := hR.eventuallyUnitary a
  rw [hUO] at hunit
  have hA := hR.tendsto_potential a
  rw [hUO] at hA
  exact tendsto_integral_transported_section_comp_affine P hP l hU (hst a) (atomsInChart 𝒜 a S) (e := fun n => (𝒟.metric (z n).time).frame a) ((𝒟.metric T.configuration.time).frame_isSmoothOn a)
    (tendstoSmoothLocally_of_tendsto_param (F := fun t x => (𝒟.metric t).frame a x) hU (𝒟.isSmoothFamily_metric a) ht) (Eventually.of_forall fun n => (𝒟.metric (z n).time).frame_isSmoothOn a)
    (hTn.mono fun n hT => hT.isSolution.isSmoothConfiguration.isConnection.smooth a) (hAC.tree_isAdmissible.isSolution.isSmoothConfiguration.isConnection.smooth a) hunit hA
    (hTn.mono fun n hT => ((hT.component_mem j).1.1.1.1 a).continuousOn) (((hAC.tree_isAdmissible.component_mem j).1.1.1.1 a).continuousOn) hχ
    (C.contDiff_innerCutoff_outerCutoff a).2.continuous (C.hasCompactSupport_outerCutoff a).1 (C.hasCompactSupport_outerCutoff a).2 (fun x => (C.cutoffs_nonneg_le_one a x).2.2.1) hL2 hL2₀ hy₀
    (not_mem_atomsInChart_of_not_mem_atoms T a S hTC.mem_iff_exists_vertex hy₀F) hy hgu hg₀ hg hb hL₀ hL hc hφ.1.continuous hφ.2 v

end SampleFunctionalConvergence
end MonopoleEquations
