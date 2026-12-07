import MonopoleEquations.ConnectionsAndCurvature.CutoffFieldDivergence
open scoped RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffFieldDivergence

theorem inner_covariantDeriv_zero_eq_sum (e : Frame) (φ : RealFourSpace → ℝ) (v : RealFourSpace) (x : RealFourSpace) :
    ⟪covariantDeriv e (0 : Connection ℝ) φ x, v⟫ = ∑ i, e.directionalDeriv i φ x • v i := by
  simp [covariantDeriv, covariantDerivAlong, PiLp.inner_apply, mul_comm]

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {Ω : Set X} {η : X → ℝ} {w : 𝒜.LocalFamily RealFourSpace}

theorem isSmoothSection_cutoffField [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜)
    (hΩ : IsOpen Ω) (hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η) (hsub : tsupport η ⊆ Ω)
    (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (𝒜.chartTargetOver Ω a))
    (hc : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a, w a x = pullbackTensorMap (G.transitionRotation a b x) 1 (w b (𝒜.transition a b x))) :
    ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection (cutoffField 𝒜 Ω η w) := by
  have hA := atlasPropertiesHold 𝒜
  have hsm := hA.isSmooth_localize hη
  refine ⟨fun a => ?_, fun a b x hx => ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    rcases mem_chartTargetOver_or_mem_chartTargetOffTSupport hsub hx with h | h
    · refine ⟨𝒜.chartTargetOver Ω a, hA.isOpen_chartImage Ω hΩ a, h, ?_⟩
      have : ContDiffOn ℝ ∞ (fun y => 𝒜.localize η a y • w a y) (𝒜.chartTargetOver Ω a) :=
        ((hsm a).mono fun y hy => hy.1).smul (hw a)
      refine (this.mono Set.inter_subset_right).congr fun y hy => ?_
      simp only [cutoffField, Set.indicator_of_mem hy.2]
    · refine ⟨chartTargetOffTSupport 𝒜 η a, isOpen_chartTargetOffTSupport a, h, ?_⟩
      exact (contDiffOn_const (c := (0 : RealFourSpace))).congr fun y hy => cutoffField_eq_zero_of_mem_chartTargetOffTSupport w hy.2
  · show cutoffField 𝒜 Ω η w a x = pullbackTensorMap (G.transitionRotation a b x) ((TransitionCocycle.trivial 𝒜 ℝ) a b x) (cutoffField 𝒜 Ω η w b (𝒜.transition a b x))
    simp only [TransitionCocycle.trivial]
    by_cases h : x ∈ 𝒜.chartTargetOver Ω a
    · have h' := (transition_mem_chartTargetOver_iff hx).2 h
      simp only [cutoffField, Set.indicator_of_mem h, Set.indicator_of_mem h', localize_transition η hx, map_smul,
        hc a b x ⟨hx, h⟩]
    · have h' : 𝒜.transition a b x ∉ 𝒜.chartTargetOver Ω b := fun h'' => h ((transition_mem_chartTargetOver_iff hx).1 h'')
      simp only [cutoffField, Set.indicator_of_notMem h, Set.indicator_of_notMem h', map_zero]

theorem isContinuous_inner_covariantDeriv_localize [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] (G : OrthonormalFrameMetric 𝒜)
    (hΩ : IsOpen Ω) (hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η) (hsub : tsupport η ⊆ Ω)
    (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (𝒜.chartTargetOver Ω a))
    (hc : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a, w a x = pullbackTensorMap (G.transitionRotation a b x) 1 (w b (𝒜.transition a b x))) :
    𝒜.IsContinuous fun a x => ⟪covariantDeriv (G.frame a) (0 : Connection ℝ) (𝒜.localize η a) x, w a x⟫ := by
  have hA := atlasPropertiesHold 𝒜
  have hCo := hasSmoothSectionCalculus G (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have hCoT := hasSmoothSectionCalculus G ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G) ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G)
  have hCA := (hasMetricConnectionCalculus_of_fact G).2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hCo.trivial_isOrthogonalCocycle (hasMetricConnectionCalculus_of_fact G).2.1
  have hl : (TransitionCocycle.trivial 𝒜 ℝ).IsSmoothSection (𝒜.localize η) := hCo.trivial_isSmoothSection_iff.2 ⟨hA.isSmooth_localize hη, hA.isCompatible_localize η⟩
  have hcv := hCA.isSmoothSection_covariantDeriv hl
  refine ⟨fun a b x hx => ?_, fun a => ?_⟩
  · by_cases h : x ∈ 𝒜.chartTargetOver Ω a
    · have e1 : covariantDeriv (G.frame a) (0 : Connection ℝ) (𝒜.localize η a) x =
          pullbackTensorMap (G.transitionRotation a b x) 1 (covariantDeriv (G.frame b) (0 : Connection ℝ) (𝒜.localize η b) (𝒜.transition a b x)) := hcv.2 a b x hx
      beta_reduce
      rw [e1, hc a b x ⟨hx, h⟩]
      exact hCoT.inner_apply_apply_eq (hCo.cotangentTensor_isOrthogonalCocycle hCo.trivial_isOrthogonalCocycle) a b x hx _ _
    · rcases mem_chartTargetOver_or_mem_chartTargetOffTSupport hsub hx.1 with h' | h'
      · exact absurd h' h
      · have h'' := (transition_mem_chartTargetOffTSupport_iff hx).2 h'
        simp only [covariantDeriv_localize_eq_zero _ h', covariantDeriv_localize_eq_zero _ h'', inner_zero_left]
  · apply continuousOn_of_locally_continuousOn
    intro x hx
    rcases mem_chartTargetOver_or_mem_chartTargetOffTSupport hsub hx with h | h
    · refine ⟨𝒜.chartTargetOver Ω a, hA.isOpen_chartImage Ω hΩ a, h, ?_⟩
      have h1 : ContinuousOn (covariantDeriv (G.frame a) (0 : Connection ℝ) (𝒜.localize η a)) (𝒜.chartTarget a) :=
        (hcv.1 a).continuousOn
      exact (h1.mono fun y hy => hy.1).inner ((hw a).continuousOn.mono fun y hy => hy.2)
    · refine ⟨chartTargetOffTSupport 𝒜 η a, isOpen_chartTargetOffTSupport a, h, ?_⟩
      exact (continuousOn_const (c := (0 : ℝ))).congr fun y hy => by
        simp only [covariantDeriv_localize_eq_zero _ hy.2, inner_zero_left]

theorem divergence_cutoffField_eq [Fact AtlasPropertiesHold] [Fact ScalarIdentities] (G : OrthonormalFrameMetric 𝒜)
    (hΩ : IsOpen Ω) (hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η) (hsub : tsupport η ⊆ Ω)
    (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (𝒜.chartTargetOver Ω a)) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    divergence (G.frame a) (0 : Connection ℝ) (cutoffField 𝒜 Ω η w a) x =
      𝒜.localize η a x * divergence (G.frame a) (0 : Connection ℝ) (w a) x +
        ⟪covariantDeriv (G.frame a) (0 : Connection ℝ) (𝒜.localize η a) x, w a x⟫ := by
  have hA := atlasPropertiesHold 𝒜
  rcases mem_chartTargetOver_or_mem_chartTargetOffTSupport hsub hx with h | h
  · have hUO := hA.isOpen_chartImage Ω hΩ a
    rw [(divergence_congr (cutoffField_eventuallyEq_smul w hUO h)).eq_of_nhds]
    have d1 : DifferentiableAt ℝ (𝒜.localize η a) x :=
      (((hA.isSmooth_localize hη) a).contDiffAt ((hA.isOpen_chartTarget a).mem_nhds hx)).differentiableAt (by simp)
    have d2 : DifferentiableAt ℝ (w a) x :=
      ((hw a).contDiffAt (hUO.mem_nhds h)).differentiableAt (by simp)
    rw [scalarIdentities.divergence_smul d1 d2, inner_covariantDeriv_zero_eq_sum]
    simp only [smul_eq_mul]
    ring
  · rw [divergence_cutoffField_eq_zero _ w h, localize_eq_zero_of_mem_chartTargetOffTSupport h, covariantDeriv_localize_eq_zero _ h]
    simp

end CutoffFieldDivergence
open CutoffFieldDivergence

theorem integralCutoffMulDivergenceEq [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegralPropertiesHold] [Fact ScalarIdentities]
    [Fact IntegralDivergenceEqZero] : IntegralCutoffMulDivergenceEq := by
  intro X _ _ _ _ _ _ _ 𝒜 G Ω η w hΩ hη hsub hw hc
  have hCo := hasSmoothSectionCalculus G (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have hCA := (hasMetricConnectionCalculus_of_fact G).2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hCo.trivial_isOrthogonalCocycle (hasMetricConnectionCalculus_of_fact G).2.1
  have hs := isSmoothSection_cutoffField G hΩ hη hsub hw hc
  have h0 := integralDivergenceEqZero G _ hs
  have hd := hCo.trivial_isSmoothSection_iff.1 (hCA.isSmoothSection_divergence hs)
  have c1 : 𝒜.IsContinuous fun a x => divergence (G.frame a) (0 : Connection ℝ) (cutoffField 𝒜 Ω η w a) x :=
    ⟨hd.2, fun a => (hd.1 a).continuousOn⟩
  have c2 := isContinuous_inner_covariantDeriv_localize G hΩ hη hsub hw hc
  have e1 : G.integral (fun a x => 𝒜.localize η a x * divergence (G.frame a) (0 : Connection ℝ) (w a) x) =
      G.integral (fun a x => divergence (G.frame a) (0 : Connection ℝ) (cutoffField 𝒜 Ω η w a) x -
        ⟪covariantDeriv (G.frame a) (0 : Connection ℝ) (𝒜.localize η a) x, w a x⟫) :=
    (integralPropertiesHold G).integral_congr fun a x hx => by rw [divergence_cutoffField_eq G hΩ hη hsub hw a x hx]; ring
  rw [e1, (integralPropertiesHold G).integral_sub c1 c2]
  have h0' : G.integral (fun a x => divergence (G.frame a) (0 : Connection ℝ) (cutoffField 𝒜 Ω η w a) x) = 0 := h0
  rw [h0']
  ring

instance instFactIntegralCutoffMulDivergenceEq
    [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegralPropertiesHold] [Fact ScalarIdentities]
    [Fact IntegralDivergenceEqZero] : Fact IntegralCutoffMulDivergenceEq := ⟨integralCutoffMulDivergenceEq⟩

end MonopoleEquations
