import MonopoleEquations.NeckMetricEstimates.ExplicitCoframe
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

structure ChartHypotheses (I : ScaledChart) (CB r : ℝ) : Prop where
  scale_eq : I.scale = r
  scale_pos : 0 < r
  scale_le_one : r ≤ 1
  one_le_centerHeight : 1 ≤ I.centerHeight
  one_le_chartBound : 1 ≤ CB
  adaptedChart : AdaptedChart I.bubblingData.constants I.bubblingData.gluing I.bubblingData.baseData CB I.initialParameter I.parameterWindow (realFourSpaceToComplexPair I.center).2 I.slope I.complexChart I.complexCoordinate I.phaseMap I.heightFunction I.depthFunction I.localKappa
  initialParameter_mem : I.initialParameter ∈ I.parameterWindow

theorem withTop_top_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

theorem hasFDerivAt_partial_snd {f : ℝ × ℂ → ℂ} {q : ℝ × ℂ} (h : DifferentiableAt ℝ f q) :
    HasFDerivAt (fun y => f (q.1, y)) (fderiv ℝ f q ∘L ContinuousLinearMap.inr ℝ ℝ ℂ) q.2 :=
  h.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)

def compInrCLM : (ℝ × ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ ℂ (ℝ × ℂ) ℂ).flip (ContinuousLinearMap.inr ℝ ℝ ℂ)
theorem compInrCLM_apply (L : ℝ × ℂ →L[ℝ] ℂ) : compInrCLM L = L ∘L ContinuousLinearMap.inr ℝ ℝ ℂ := rfl

variable (I : ScaledChart)
def chartParameterPoint (w : ℝ × RealFourSpace) : ℝ × ℂ := (w.1, scaledSecondCoord I w.2)
def initialParameterPoint (w : ℝ × RealFourSpace) : ℝ × ℂ := (I.initialParameter, scaledSecondCoord I w.2)
def fderivViaPhase (w : ℝ × RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  ofComplexCoords (firstComplexCoord + I.centerHeight⁻¹ • ((compInrCLM (fderiv ℝ I.phaseMap (chartParameterPoint I w)) - compInrCLM (fderiv ℝ I.phaseMap (initialParameterPoint I w))) ∘L secondComplexCoord))
    (compInrCLM (fderiv ℝ I.complexCoordinate (chartParameterPoint I w)) ∘L secondComplexCoord)
def smoothSet : Set (ℝ × RealFourSpace) := {w | w.2 ∈ ball (0 : RealFourSpace) 1 ∧ IsSmoothNear I.phaseMap (chartParameterPoint I w) ∧ IsSmoothNear I.complexCoordinate (chartParameterPoint I w) ∧ IsSmoothNear I.heightFunction (chartParameterPoint I w)}

theorem scaledSecondCoord_eq (ξ : RealFourSpace) : scaledSecondCoord I ξ = realScalarMul I.scale (secondComplexCoord ξ) := by rw [scaledSecondCoord, secondComplexCoord_eq]

theorem continuous_scaledSecondCoord : Continuous (scaledSecondCoord I) := by
  have : scaledSecondCoord I = fun ξ => realScalarMul I.scale (secondComplexCoord ξ) := funext (scaledSecondCoord_eq I)
  rw [this]; exact (realScalarMul I.scale).continuous.comp secondComplexCoord.continuous

theorem continuous_chartParameterPoint : Continuous (chartParameterPoint I) := continuous_fst.prodMk ((continuous_scaledSecondCoord I).comp continuous_snd)

theorem isOpen_setOf_isSmoothNear {f : ℝ × ℂ → ℂ} : IsOpen {q | IsSmoothNear f q} := isOpen_setOfPred_eventually_nhds
theorem isOpen_setOf_isSmoothNear_real {f : ℝ × ℂ → ℝ} : IsOpen {q | IsSmoothNear f q} := isOpen_setOfPred_eventually_nhds

theorem isOpen_smoothSet : IsOpen (smoothSet I) :=
  (isOpen_ball.preimage continuous_snd).inter (((isOpen_setOf_isSmoothNear).preimage (continuous_chartParameterPoint I)).inter
    (((isOpen_setOf_isSmoothNear).preimage (continuous_chartParameterPoint I)).inter ((isOpen_setOf_isSmoothNear_real).preimage (continuous_chartParameterPoint I))))

variable {I} {CB r : ℝ}

theorem norm_scaledSecondCoord_le (h : ChartHypotheses I CB r) (ξ : RealFourSpace) : ‖scaledSecondCoord I ξ‖ ≤ ‖ξ‖ := by
  rw [scaledSecondCoord_eq, realScalarMul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, h.scale_eq, abs_of_pos h.scale_pos]
  calc r * ‖secondComplexCoord ξ‖ ≤ 1 * ‖ξ‖ := mul_le_mul h.scale_le_one (norm_secondComplexCoord_le ξ) (norm_nonneg _) zero_le_one
    _ = ‖ξ‖ := one_mul _

theorem scaledSecondCoord_mem_ball (h : ChartHypotheses I CB r) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) : scaledSecondCoord I ξ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at *; exact lt_of_le_of_lt (norm_scaledSecondCoord_le h ξ) hξ

theorem chartParameterPoint_mem (h : ChartHypotheses I CB r) {w : ℝ × RealFourSpace} (hw : w ∈ I.domain) : chartParameterPoint I w ∈ I.parameterWindow ×ˢ ball (0 : ℂ) 1 :=
  ⟨hw.1, scaledSecondCoord_mem_ball h hw.2⟩
theorem initialParameterPoint_mem (h : ChartHypotheses I CB r) {w : ℝ × RealFourSpace} (hw : w.2 ∈ ball (0 : RealFourSpace) 1) :
    initialParameterPoint I w ∈ I.parameterWindow ×ˢ ball (0 : ℂ) 1 := ⟨h.initialParameter_mem, scaledSecondCoord_mem_ball h hw⟩

theorem domain_subset_smoothSet (h : ChartHypotheses I CB r) : I.domain ⊆ smoothSet I := fun w hw =>
  ⟨hw.2, (h.adaptedChart.jetBound.2.1 _ (chartParameterPoint_mem h hw)).1, (h.adaptedChart.jetBound.1 _ (chartParameterPoint_mem h hw)).1, (h.adaptedChart.jetBound.2.2.1 _ (chartParameterPoint_mem h hw)).1⟩

theorem differentiableAt_ofReal_localKappa_mul_I (h : ChartHypotheses I CB r) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℝ (fun y => ((I.localKappa y : ℝ) : ℂ) * Complex.I) t := by
  have hk := (h.adaptedChart.contDiffOn_shear.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt withTop_top_ne_zero
  exact (Complex.ofRealCLM.differentiableAt.comp t hk).mul_const _

theorem fderivShiftedPhase_eq (h : ChartHypotheses I CB r) {σ : ℝ} {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (hp : IsSmoothNear I.phaseMap (σ, t)) :
    fderivShiftedPhase I σ t = compInrCLM (fderiv ℝ I.phaseMap (σ, t)) + fderiv ℝ (fun y => ((I.localKappa y : ℝ) : ℂ) * Complex.I) t := by
  have h1 := hasFDerivAt_partial_snd (q := (σ, t)) (hp.self_of_nhds.differentiableAt withTop_top_ne_zero)
  have h2 := (differentiableAt_ofReal_localKappa_mul_I h ht).hasFDerivAt
  show fderiv ℝ (fun y => I.phaseMap (σ, y) + ((I.localKappa y : ℝ) : ℂ) * Complex.I) t = _
  exact (h1.add h2).fderiv

theorem differentiableAt_shiftedPhase (h : ChartHypotheses I CB r) {σ : ℝ} {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (hp : IsSmoothNear I.phaseMap (σ, t)) :
    DifferentiableAt ℝ (shiftedPhase I σ) t :=
  ((hasFDerivAt_partial_snd (q := (σ, t)) (hp.self_of_nhds.differentiableAt withTop_top_ne_zero)).differentiableAt).add
    (differentiableAt_ofReal_localKappa_mul_I h ht)

theorem fderivChartCoordinate_eq {σ : ℝ} {t : ℂ} (hp : IsSmoothNear I.complexCoordinate (σ, t)) : fderivChartCoordinate I σ t = compInrCLM (fderiv ℝ I.complexCoordinate (σ, t)) :=
  (hasFDerivAt_partial_snd (q := (σ, t)) (hp.self_of_nhds.differentiableAt withTop_top_ne_zero)).fderiv

theorem centerHeight_pos (h : ChartHypotheses I CB r) : 0 < I.centerHeight := lt_of_lt_of_le zero_lt_one h.one_le_centerHeight

theorem scaledCoframe_eq_fderivViaPhase (h : ChartHypotheses I CB r) {w : ℝ × RealFourSpace} (hw : w ∈ smoothSet I) : I.scaledCoframe w = fderivViaPhase I w := by
  have ht := scaledSecondCoord_mem_ball h hw.1
  have hp0 : IsSmoothNear I.phaseMap (I.initialParameter, scaledSecondCoord I w.2) := (h.adaptedChart.jetBound.2.1 _ (initialParameterPoint_mem h hw.1)).1
  rw [scaledCoframe_eq_explicitCoframe_of_differentiableAt I (h.scale_eq ▸ h.scale_pos) (centerHeight_pos h) (differentiableAt_shiftedPhase h ht hp0), explicitCoframe, fderivViaPhase, fderivShiftedPhase_eq h ht hw.2.1, fderivShiftedPhase_eq h ht hp0,
    fderivChartCoordinate_eq hw.2.2.1]
  congr 3
  rw [add_sub_add_right_eq_sub]; rfl

theorem scaledCoframe_eventuallyEq_fderivViaPhase (h : ChartHypotheses I CB r) {z : ℝ × RealFourSpace} (hz : z ∈ I.domain) : I.scaledCoframe =ᶠ[𝓝 z] fderivViaPhase I :=
  Filter.eventually_of_mem ((isOpen_smoothSet I).mem_nhds (domain_subset_smoothSet h hz)) fun _ hw => scaledCoframe_eq_fderivViaPhase h hw

end ScaledCoframeBounds
end MonopoleEquations
