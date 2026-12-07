import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology Manifold
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace PartitionOfUnityDivergence

theorem divergence_finset_sum {ι : Type} (s : Finset ι) {e : Frame} {f : ι → RealFourSpace → RealFourSpace} {x : RealFourSpace}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    divergence e (0 : Connection ℝ) (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, divergence e (0 : Connection ℝ) (f a) x := by
  show ∑ i, covariantDerivAlong e ((0 : Connection ℝ).cotangentTensor e) i (fun y => ∑ a ∈ s, f a y) x i =
    ∑ a ∈ s, ∑ i, covariantDerivAlong e ((0 : Connection ℝ).cotangentTensor e) i (f a) x i
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariantDerivAlong_finset_sum s hf i]
  exact map_sum (piLpProj ℝ i) _ s

theorem divergence_fun_zero (e : Frame) (y : RealFourSpace) : divergence e (0 : Connection ℝ) (fun _ => (0 : RealFourSpace)) y = 0 := by
  show ∑ i, covariantDerivAlong e ((0 : Connection ℝ).cotangentTensor e) i (fun _ => (0 : RealFourSpace)) y i = 0
  simp [covariantDerivAlong, Frame.directionalDeriv]

theorem atlasPropertiesHold [h : Fact AtlasPropertiesHold] : AtlasPropertiesHold := h.out
theorem hasSmoothSectionCalculus [h : Fact HasSmoothSectionCalculus] : HasSmoothSectionCalculus := h.out
theorem hasMetricConnectionCalculus [h : Fact HasMetricConnectionCalculus] : HasMetricConnectionCalculus := h.out
theorem integralPropertiesHold [h : Fact IntegralPropertiesHold] : IntegralPropertiesHold := h.out
theorem localDivergenceTheorem [h : Fact LocalDivergenceTheorem] : LocalDivergenceTheorem := h.out

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

def cutoffFamily (χ : Fin 𝒜.numCharts → X → ℝ) (w : 𝒜.LocalFamily RealFourSpace) (a : Fin 𝒜.numCharts) : 𝒜.LocalFamily RealFourSpace :=
  fun b x => 𝒜.localize (χ a) b x • w b x

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem isSmoothSection_cutoffFamily [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {χ : Fin 𝒜.numCharts → X → ℝ} (hPU : 𝒜.IsPartitionOfUnity χ)
    {w : 𝒜.LocalFamily RealFourSpace} (hw : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection w) (a : Fin 𝒜.numCharts) :
    ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection (cutoffFamily χ w a) :=
  (hasSmoothSectionCalculus G ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G) ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G)).isSmoothSection_smul
    ((atlasPropertiesHold 𝒜).isCompatible_localize (χ a)) ((atlasPropertiesHold 𝒜).isSmooth_localize (hPU.contMDiff a)) hw

theorem isContinuous_divergence_and_isSmooth [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] (G : OrthonormalFrameMetric 𝒜) {v : 𝒜.LocalFamily RealFourSpace}
    (hv : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection v) :
    𝒜.IsContinuous (fun a => divergence (G.frame a) (0 : Connection ℝ) (v a)) ∧ 𝒜.IsSmooth (fun a => divergence (G.frame a) (0 : Connection ℝ) (v a)) := by
  have hc := hasMetricConnectionCalculus G
  have hcoc := hasSmoothSectionCalculus G (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have h1 := ((hc.2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hcoc.trivial_isOrthogonalCocycle (hc.2.1 (W := ℝ))).isSmoothSection_divergence hv)
  have h2 := hcoc.trivial_isSmoothSection_iff.1 h1
  exact ⟨⟨h2.2, fun a => (h2.1 a).continuousOn⟩, h2.1⟩

theorem eqOnTargets_divergence_sum_cutoffFamily [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {χ : Fin 𝒜.numCharts → X → ℝ} (hPU : 𝒜.IsPartitionOfUnity χ)
    {w : 𝒜.LocalFamily RealFourSpace} (hw : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection w) :
    𝒜.EqOnTargets (fun b => divergence (G.frame b) (0 : Connection ℝ) (w b))
      (fun b x => ∑ a, divergence (G.frame b) (0 : Connection ℝ) (cutoffFamily χ w a b) x) := by
  intro b x hx
  have hU : 𝒜.chartTarget b ∈ 𝓝 x := (atlasPropertiesHold 𝒜).isOpen_chartTarget b |>.mem_nhds hx
  have hev : w b =ᶠ[𝓝 x] fun y => ∑ a, cutoffFamily χ w a b y := by
    filter_upwards [hU] with y _
    simp only [cutoffFamily, ← Finset.sum_smul, FiniteAtlas.localize, Function.comp, hPU.sum_eq_one, one_smul]
  simp only
  rw [(divergence_congr hev).eq_of_nhds, divergence_finset_sum]
  intro a _
  exact ((isSmoothSection_cutoffFamily G hPU hw a).1 b).contDiffAt hU |>.differentiableAt (by simp)

theorem integral_divergence_cutoffFamily_eq_zero [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact LocalDivergenceTheorem]
    [MeasurableSpace X] [BorelSpace X] [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜)
    {χ : Fin 𝒜.numCharts → X → ℝ} (hPU : 𝒜.IsPartitionOfUnity χ)
    {w : 𝒜.LocalFamily RealFourSpace} (hw : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection w) (a : Fin 𝒜.numCharts) :
    G.integral (fun b => divergence (G.frame b) (0 : Connection ℝ) (cutoffFamily χ w a b)) = 0 := by
  have hA := atlasPropertiesHold 𝒜
  have hK := hA.isCompact_image_chart a (tsupport (χ a)) (isClosed_tsupport _) (hPU.tsupport_subset a)
  have hs := isSmoothSection_cutoffFamily G hPU hw a
  have hf := isContinuous_divergence_and_isSmooth G hs
  rw [(integralPropertiesHold G).int_eq_setIntegral_chart_of_isCompact a hf.1 hK.1 hK.2 ?_]
  · refine localDivergenceTheorem (G.frame_isSmoothOn a) hK.1 hK.2 ((hs.1 a).of_le (by simp)) ?_
    intro x hx hxK
    have h0 : χ a ((𝒜.chart a).symm x) = 0 := by
      by_contra h
      exact hxK ⟨(𝒜.chart a).symm x, subset_tsupport _ h, (𝒜.chart a).right_inv hx⟩
    simp only [cutoffFamily, FiniteAtlas.localize, Function.comp, h0, zero_smul]
  · intro p hp
    have hpt : p ∉ tsupport (χ a) := by
      intro h
      apply hp
      refine ⟨𝒜.chart a p, ⟨p, h, rfl⟩, (𝒜.chart a).left_inv (hPU.tsupport_subset a h)⟩
    have hχ : χ a =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.1 hpt
    set b := 𝒜.chartIndex p
    have hpb : p ∈ (𝒜.chart b).source := hA.mem_chart_chartIndex_source p
    have hy : 𝒜.chart b p ∈ (𝒜.chart b).target := (𝒜.chart b).map_source hpb
    have ht : Filter.Tendsto (𝒜.chart b).symm (𝓝 (𝒜.chart b p)) (𝓝 p) := by
      have := (𝒜.chart b).continuousAt_symm hy
      rwa [ContinuousAt, (𝒜.chart b).left_inv hpb] at this
    have hev : cutoffFamily χ w a b =ᶠ[𝓝 (𝒜.chart b p)] fun _ => (0 : RealFourSpace) := by
      filter_upwards [ht.eventually hχ] with z hz
      simp only [cutoffFamily, FiniteAtlas.localize, Function.comp, hz, Pi.zero_apply, zero_smul]
    show divergence (G.frame b) (0 : Connection ℝ) (cutoffFamily χ w a b) (𝒜.chart b p) = 0
    rw [(divergence_congr hev).eq_of_nhds, divergence_fun_zero]

end PartitionOfUnityDivergence

open PartitionOfUnityDivergence in
theorem integralDivergenceEqZero_of_localDivergenceTheorem [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact LocalDivergenceTheorem] :
    IntegralDivergenceEqZero := by
  intro X _ _ _ _ _ _ _ 𝒜 G w hw
  obtain ⟨χ, hPU⟩ := (atlasPropertiesHold 𝒜).exists_isPartitionOfUnity
  have hM := integralPropertiesHold G
  rw [hM.integral_congr (eqOnTargets_divergence_sum_cutoffFamily G hPU hw)]
  have := hM.integral_finset_sum Finset.univ (f := fun a b => divergence (G.frame b) (0 : Connection ℝ) (cutoffFamily χ w a b))
    (fun a _ => (isContinuous_divergence_and_isSmooth G (isSmoothSection_cutoffFamily G hPU hw a)).1)
  refine this.trans ?_
  exact Finset.sum_eq_zero fun a _ => integral_divergence_cutoffFamily_eq_zero G hPU hw a

instance instFactIntegralDivergenceEqZero
    [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact LocalDivergenceTheorem] :
    Fact IntegralDivergenceEqZero := ⟨integralDivergenceEqZero_of_localDivergenceTheorem⟩

end MonopoleEquations
