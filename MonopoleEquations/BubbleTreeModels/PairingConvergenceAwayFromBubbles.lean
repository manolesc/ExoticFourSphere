import MonopoleEquations.BubbleTreeModels.LeftRightMultiplicationInvertible
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem tendsto_evalSampleFunctional_chartPairing [Fact TendstoIntegralOfContinuousConvergence] [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact IntegralPropertiesHold] (h𝒜 : 𝒜.IsAdmissible)
    (hP : P.IsQuaternionicUnitary) (hst : 𝒜.HasConvexCharts) {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V}
    {ε₀ : ℝ} {k : ℕ} {ι : Type} {l : Ultrafilter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}
    {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
    {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}
    (hAC : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (C : ChartCutoffs 𝒜)
    {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s}
    (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hgood : T.IsGenericParameter σ as θ₀)
    (hwt : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) (j : Fin k) (a : Fin 𝒜.numCharts) {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (v : V) :
    Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).evalSampleFunctional 𝒟.metric C σ (fun _ => none) (θ n) j (.chartPairing a φ v))
      l (𝓝 (T.evalSampleFunctional 𝒟.metric C σ as θ₀ j (.chartPairing a φ v))) := by
  classical
  by_cases hex : ∃ x, x ∈ 𝒜.chartTarget a
  · have hwa := (ChartCutoffEstimates.cutoffs_ne_zero_of_weightDensity_ne_zero T 𝒟.metric C σ as θ₀ ε₀ hwt).1 a
    rw [if_pos hex] at hwa
    have hy₀ := (ChartCutoffEstimates.outerCutoff_eq_one_of_innerCutoff_ne_zero C hwa).2.2
    have key := tendsto_integral_rootChart_of_tendstoBubbleTree h𝒜 hP hst hAC C a j hy₀ (hgood.1 a) (hΘ.1 a).1 (gg := fun n => ((θ n).1 a).2.1)
      (fun n => ((θ n).1 a).2.2) (θ₀.1 a).2.2 ((hΘ.1 a).2 hy₀) (tendsto_const_nhds (x := (0 : RealFourSpace)))
      (L := fun _ => ContinuousLinearMap.id ℝ RealFourSpace) ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩
      tendsto_const_nhds (tendsto_const_nhds (x := (1 : ℝ))) hφ v
    simpa [BubbleTree.evalSampleFunctional, BubbleTree.localModel, ChartPotentialData.sectionPairing, ChartPotentialData.radialGauge, BubbleTree.ofStabilizedConfiguration] using key
  · have h0 : ∀ x, C.outerCutoff a x = 0 := fun x => by
      by_contra h
      exact hex ⟨x, (C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ h)⟩
    simp [BubbleTree.evalSampleFunctional, BubbleTree.localModel, ChartPotentialData.sectionPairing, h0]

theorem tendsto_evalSampleFunctional_vertexPairing_of_eq_none [Fact TendstoIntegralOfContinuousConvergence] [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact IntegralPropertiesHold] [Fact LeftRightMulIsDoubleCover]
    (h𝒜 : 𝒜.IsAdmissible)
    (hP : P.IsQuaternionicUnitary) (hst : 𝒜.HasConvexCharts) {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V}
    {ε₀ : ℝ} {k : ℕ} {ι : Type} {l : Ultrafilter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}
    {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
    {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}
    (hAC : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (C : ChartCutoffs 𝒜)
    {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s}
    (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hgood : T.IsGenericParameter σ as θ₀)
    (hwt : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) (j : Fin k) (i : Fin σ.numNodes) (hi : as i = none)
    {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (v : V) :
    Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).evalSampleFunctional 𝒟.metric C σ (fun _ => none) (θ n) j (.vertexPairing i φ v))
      l (𝓝 (T.evalSampleFunctional 𝒟.metric C σ as θ₀ j (.vertexPairing i φ v))) := by
  classical
  set a := σ.chartIndex i
  have hN := hΘ.2 i
  rw [hi] at hN
  obtain ⟨hpos, hconv, hgc⟩ := hN
  have hρ := (ChartCutoffEstimates.cutoffs_ne_zero_of_weightDensity_ne_zero T 𝒟.metric C σ as θ₀ ε₀ hwt).2 i
  rw [hi] at hρ
  have hy₀ : (θ₀.2 i).1 ∈ 𝒜.chartTarget a := (ChartCutoffEstimates.outerCutoff_eq_one_of_innerCutoff_ne_zero C hρ).2.2
  have hF : (θ₀.2 i).1 ∉ T.atoms a none := by have := hgood.2.1 i; rwa [hi] at this
  set P0 : RealFourSpace × ℝ × GaugeGroup 1 0 := ((θ₀.2 i).1, (θ₀.2 i).2.1, (θ₀.2 i).2.2.1)
  have hy : Tendsto (fun n => ((θ n).2 i).1) l (𝓝 (θ₀.2 i).1) :=
    (Continuous.tendsto (continuous_fst (X := RealFourSpace) (Y := ℝ × GaugeGroup 1 0)) P0).comp hconv
  have hlam : Tendsto (fun n => ((θ n).2 i).2.1) l (𝓝 (θ₀.2 i).2.1) :=
    (Continuous.tendsto ((continuous_fst (X := ℝ) (Y := GaugeGroup 1 0)).comp
      (continuous_snd (X := RealFourSpace) (Y := ℝ × GaugeGroup 1 0))) P0).comp hconv
  have hq : Tendsto (fun n => ((θ n).2 i).2.2.1) l (𝓝 (θ₀.2 i).2.2.1) :=
    (Continuous.tendsto ((continuous_snd (X := ℝ) (Y := GaugeGroup 1 0)).comp
      (continuous_snd (X := RealFourSpace) (Y := ℝ × GaugeGroup 1 0))) P0).comp hconv
  have ht : Tendsto (fun n => (z n).time) l (𝓝 T.configuration.time) := (hAC.tendsto_changeCharts a).tendsto_base.tendsto_time
  have he : Tendsto (fun n => (𝒟.metric (z n).time).frame a ((θ n).2 i).1) l (𝓝 ((𝒟.metric T.configuration.time).frame a (θ₀.2 i).1)) := by
    have hc : ContinuousAt (fun w : ℝ × RealFourSpace => (𝒟.metric w.1).frame a w.2) (T.configuration.time, (θ₀.2 i).1) :=
      ((𝒟.isSmoothFamily_metric a).continuousOn.continuousAt ((isOpen_univ.prod (h𝒜.isOpen_chartTarget a)).mem_nhds
        ⟨mem_univ _, hy₀⟩))
    exact hc.tendsto.comp (ht.prodMk_nhds hy)
  have hA : Tendsto (fun n => leftRightMulCLM (((θ n).2 i).2.2.1.1.1 0) 1) l (𝓝 (leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1)) :=
    (continuous_leftRightMulCLM_one.tendsto _).comp ((continuous_gaugeGroup_coe_apply_zero.tendsto _).comp hq)
  have hL := (hlam.smul (he.mul hA))
  have hL₀ : ((θ₀.2 i).2.1 • ((𝒟.metric T.configuration.time).frame a (θ₀.2 i).1 ∘L leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1)).IsInvertible :=
    isInvertible_smul ((((𝒟.metric T.configuration.time).frame_isSmoothOn a).isInvertible _ hy₀).comp (isInvertible_leftRightMulCLM (ChartCutoffEstimates.norm_gaugeGroup_one_zero_eq_one _) norm_one))
      hpos.ne'
  have key := tendsto_integral_rootChart_of_tendstoBubbleTree h𝒜 hP hst hAC C a j hy₀ hF hy (gg := fun n => ((θ n).2 i).2.2.2.1)
    (fun n => ((θ n).2 i).2.2.2.2) (θ₀.2 i).2.2.2.2 hgc hy hL₀ hL (hlam.pow 2) hφ v
  simpa [BubbleTree.evalSampleFunctional, BubbleTree.localModel, ChartPotentialData.sectionPairing, ChartPotentialData.radialGauge, ChartPotentialData.affineChart, ChartPotentialData.linearPart, BubbleTree.ofStabilizedConfiguration, hi] using key

end SampleFunctionalConvergence
end MonopoleEquations
