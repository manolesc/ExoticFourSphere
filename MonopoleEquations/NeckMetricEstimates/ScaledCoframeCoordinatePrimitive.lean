import MonopoleEquations.NeckMetricEstimates.ChartPrimitive
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

variable {I : ScaledChart} {CB r : ℝ}

theorem eventually_mem_smoothSet_slice {σ : ℝ} {ξ : RealFourSpace} (hw : (σ, ξ) ∈ smoothSet I) : ∀ᶠ y in 𝓝 ξ, (σ, y) ∈ smoothSet I :=
  ((isOpen_smoothSet I).preimage (continuous_const.prodMk continuous_id)).mem_nhds hw

theorem contDiffAt_chartPrimitive (h : ChartHypotheses I CB r) {σ : ℝ} {y : RealFourSpace} (hy : (σ, y) ∈ smoothSet I) : ContDiffAt ℝ ∞ (chartPrimitive I σ) y := by
  have hs := scaledSecondCoord_mem_ball h hy.1
  have cH : ContDiffAt ℝ ∞ (shiftedPhase I σ) (realScalarMul I.scale (realFourSpaceToComplexPair y).2) := contDiffAt_shiftedPhase h hs hy.2.1.self_of_nhds
  have cH0 : ContDiffAt ℝ ∞ (shiftedPhase I I.initialParameter) (realScalarMul I.scale (realFourSpaceToComplexPair y).2) :=
    contDiffAt_shiftedPhase h hs (h.adaptedChart.jetBound.2.1 _ (initialParameterPoint_mem (w := (σ, y)) h hy.1)).1.self_of_nhds
  have cZ : ContDiffAt ℝ ∞ (fun t => I.complexCoordinate (σ, t)) (realScalarMul I.scale (realFourSpaceToComplexPair y).2) := contDiffAt_complexCoordinate_slice hy.2.2.1.self_of_nhds
  have cf : ContDiffAt ℝ ∞ (rescaledFirstComponent I σ) (secondComplexCoord y) := by
    rw [secondComplexCoord_eq]
    exact (realScalarMul _).contDiff.contDiffAt.comp _ ((cH.comp _ (realScalarMul I.scale).contDiff.contDiffAt).sub
      (cH0.comp _ (realScalarMul I.scale).contDiff.contDiffAt))
  have cg : ContDiffAt ℝ ∞ (rescaledSecondComponent I σ) (secondComplexCoord y) := by
    rw [secondComplexCoord_eq]
    exact (realScalarMul _).contDiff.contDiffAt.comp _ (cZ.comp _ (realScalarMul I.scale).contDiff.contDiffAt)
  have e : chartPrimitive I σ = fun x => complexPairCLE (((1 : ℝ) : ℂ) * firstComplexCoord x + rescaledFirstComponent I σ (secondComplexCoord x), rescaledSecondComponent I σ (secondComplexCoord x)) := by
    funext x; rw [complexPairCLE_apply, firstComplexCoord_eq, secondComplexCoord_eq]; rfl
  rw [e]
  exact (complexPairCLE : (ℂ × ℂ) →L[ℝ] RealFourSpace).contDiff.contDiffAt.comp y
    (((contDiffAt_const.mul firstComplexCoord.contDiff.contDiffAt).add (cf.comp y secondComplexCoord.contDiff.contDiffAt)).prodMk
      (cg.comp y secondComplexCoord.contDiff.contDiffAt))

theorem hasFDerivAt_chartPrimitive (h : ChartHypotheses I CB r) {σ : ℝ} {y : RealFourSpace} (hy : (σ, y) ∈ smoothSet I) :
    HasFDerivAt (chartPrimitive I σ) (explicitCoframe I (σ, y)) y := by
  have hs := scaledSecondCoord_mem_ball h hy.1
  exact hasFDerivAt_chartPrimitive_of_differentiableAt h (differentiableAt_shiftedPhase h hs hy.2.1) (differentiableAt_shiftedPhase h hs (h.adaptedChart.jetBound.2.1 _ (initialParameterPoint_mem (w := (σ, y)) h hy.1)).1)
    (hasFDerivAt_partial_snd (q := (σ, scaledSecondCoord I y)) (hy.2.2.1.self_of_nhds.differentiableAt withTop_top_ne_zero)).differentiableAt

theorem isCoordinatePrimitive_scaledCoframe (h : ChartHypotheses I CB r) {σ : ℝ} {ξ : RealFourSpace} (hw : (σ, ξ) ∈ smoothSet I) (hinv : (I.scaledCoframe (σ, ξ)).IsInvertible) :
    IsCoordinatePrimitive (fun y => I.scaledCoframe (σ, y)) (chartPrimitive I σ) ξ :=
  ⟨(eventually_mem_smoothSet_slice hw).mono fun y hy => contDiffAt_chartPrimitive h hy,
    (eventually_mem_smoothSet_slice hw).mono fun y hy => by show I.scaledCoframe (σ, y) = _; rw [scaledCoframe_eq_explicitCoframe_of_mem_ball (w := (σ, y)) h hy.1, (hasFDerivAt_chartPrimitive h hy).fderiv], hinv⟩

theorem eventually_isInvertible_of_norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → (RealFourSpace →L[ℝ] RealFourSpace)} {z : E}
    (hc : ContinuousAt T z) {c : ℝ} (hc0 : 0 < c) (hl : ∀ v, c * ‖v‖ ≤ ‖T z v‖) :
    ∀ᶠ w in 𝓝 z, (T w).IsInvertible := by
  have := hc.eventually (Metric.ball_mem_nhds (T z) (half_pos hc0))
  refine this.mono fun w hw => InvertibleOperatorSmoothness.isInvertible_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  rw [dist_eq_norm] at hw
  have h1 : ‖T z v‖ ≤ ‖T w - T z‖ * ‖v‖ := by
    have : T z v = -((T w - T z) v) := by simp [hv]
    rw [this, norm_neg]; exact (T w - T z).le_opNorm v
  have h2 : c * ‖v‖ ≤ c / 2 * ‖v‖ :=
    le_trans (hl v) (le_trans h1 (mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)))
  have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.1 this

end ScaledCoframeBounds
end MonopoleEquations
