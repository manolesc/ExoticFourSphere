import MonopoleEquations.NeckMetricEstimates.WidthShiftedCoframeBounds
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

theorem isSmoothNear_prodMk {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {f : E → A} {g : E → B} {x : E}
    (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => (f y, g y)) x :=
  (hf.and hg).mono fun _ h => h.1.prodMk h.2

theorem map_ofReal_mul (L : ℂ →L[ℝ] ℂ) (c : ℝ) (z : ℂ) : L ((c : ℂ) * z) = (c : ℂ) * L z := by
  rw [← Complex.real_smul, map_smul, Complex.real_smul]

variable {I : ScaledChart} {CB r : ℝ}

theorem contDiffAt_shiftedPhase (h : ChartHypotheses I CB r) {σ : ℝ} {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) (hp : ContDiffAt ℝ ∞ I.phaseMap (σ, s)) :
    ContDiffAt ℝ ∞ (shiftedPhase I σ) s := by
  have h1 : ContDiffAt ℝ ∞ (fun y => I.phaseMap (σ, y)) s :=
    hp.comp s (contDiffAt_const.prodMk contDiffAt_id)
  have h2 : ContDiffAt ℝ ∞ (fun y => ((I.localKappa y : ℝ) : ℂ) * Complex.I) s :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp s (h.adaptedChart.contDiffOn_shear.contDiffAt (isOpen_ball.mem_nhds hs))).mul
      contDiffAt_const
  exact h1.add h2

theorem contDiffAt_complexCoordinate_slice {σ : ℝ} {s : ℂ} (hp : ContDiffAt ℝ ∞ I.complexCoordinate (σ, s)) : ContDiffAt ℝ ∞ (fun y => I.complexCoordinate (σ, y)) s :=
  hp.comp s (contDiffAt_const.prodMk contDiffAt_id)

def rescaledFirstComponent (I : ScaledChart) (σ : ℝ) (t : ℂ) : ℂ := realScalarMul (I.scale * I.centerHeight)⁻¹ (shiftedPhase I σ (realScalarMul I.scale t) - shiftedPhase I I.initialParameter (realScalarMul I.scale t))
def rescaledSecondComponent (I : ScaledChart) (σ : ℝ) (t : ℂ) : ℂ := realScalarMul I.scale⁻¹ (I.complexCoordinate (σ, realScalarMul I.scale t))

def chartPrimitive (I : ScaledChart) (σ : ℝ) (ξ : RealFourSpace) : RealFourSpace :=
  complexPairToRealFourSpace (((1 : ℝ) : ℂ) * (realFourSpaceToComplexPair ξ).1 + rescaledFirstComponent I σ (realFourSpaceToComplexPair ξ).2, rescaledSecondComponent I σ (realFourSpaceToComplexPair ξ).2)

theorem hasFDerivAt_chartPrimitive_of_differentiableAt (h : ChartHypotheses I CB r) {σ : ℝ} {ξ : RealFourSpace} (h1 : DifferentiableAt ℝ (shiftedPhase I σ) (scaledSecondCoord I ξ))
    (h0 : DifferentiableAt ℝ (shiftedPhase I I.initialParameter) (scaledSecondCoord I ξ)) (hZ : DifferentiableAt ℝ (fun y => I.complexCoordinate (σ, y)) (scaledSecondCoord I ξ)) :
    HasFDerivAt (chartPrimitive I σ) (explicitCoframe I (σ, ξ)) ξ := by
  have hr : I.scale ≠ 0 := (h.scale_eq ▸ h.scale_pos).ne'
  have ha : I.centerHeight ≠ 0 := (centerHeight_pos h).ne'
  have a1 : HasFDerivAt (fun t => shiftedPhase I σ (realScalarMul I.scale t)) (fderivShiftedPhase I σ (scaledSecondCoord I ξ) ∘L realScalarMul I.scale) (realFourSpaceToComplexPair ξ).2 :=
    HasFDerivAt.comp (realFourSpaceToComplexPair ξ).2 (h1.hasFDerivAt : HasFDerivAt (shiftedPhase I σ) _ (realScalarMul I.scale (realFourSpaceToComplexPair ξ).2))
      (realScalarMul I.scale).hasFDerivAt
  have a2 : HasFDerivAt (fun t => shiftedPhase I I.initialParameter (realScalarMul I.scale t)) (fderivShiftedPhase I I.initialParameter (scaledSecondCoord I ξ) ∘L realScalarMul I.scale) (realFourSpaceToComplexPair ξ).2 :=
    HasFDerivAt.comp (realFourSpaceToComplexPair ξ).2 (h0.hasFDerivAt : HasFDerivAt (shiftedPhase I I.initialParameter) _ (realScalarMul I.scale (realFourSpaceToComplexPair ξ).2))
      (realScalarMul I.scale).hasFDerivAt
  have hf : HasFDerivAt (rescaledFirstComponent I σ) (realScalarMul (I.scale * I.centerHeight)⁻¹ ∘L (fderivShiftedPhase I σ (scaledSecondCoord I ξ) ∘L realScalarMul I.scale - fderivShiftedPhase I I.initialParameter (scaledSecondCoord I ξ) ∘L realScalarMul I.scale))
      (realFourSpaceToComplexPair ξ).2 := (realScalarMul (I.scale * I.centerHeight)⁻¹).hasFDerivAt.comp _ (a1.sub a2)
  have a3 : HasFDerivAt (fun t => I.complexCoordinate (σ, realScalarMul I.scale t)) (fderivChartCoordinate I σ (scaledSecondCoord I ξ) ∘L realScalarMul I.scale) (realFourSpaceToComplexPair ξ).2 :=
    HasFDerivAt.comp (realFourSpaceToComplexPair ξ).2 (hZ.hasFDerivAt : HasFDerivAt (fun y => I.complexCoordinate (σ, y)) _ (realScalarMul I.scale (realFourSpaceToComplexPair ξ).2))
      (realScalarMul I.scale).hasFDerivAt
  have hg : HasFDerivAt (rescaledSecondComponent I σ) (realScalarMul I.scale⁻¹ ∘L (fderivChartCoordinate I σ (scaledSecondCoord I ξ) ∘L realScalarMul I.scale)) (realFourSpaceToComplexPair ξ).2 :=
    (realScalarMul I.scale⁻¹).hasFDerivAt.comp _ a3
  have := hasFDerivAt_triangularMap 1 _ _ _ _ ξ hf hg
  convert this using 1
  · rfl
  refine clm_ext_complexCoords (fun v => ?_) (fun v => ?_)
  · simp only [explicitCoframe, firstComplexCoord_ofComplexCoords, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, realScalarMul_apply, one_smul]
    rw [map_ofReal_mul, map_ofReal_mul, Complex.real_smul]
    have hr' : (I.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    have ha' : (I.centerHeight : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
    push_cast; field_simp
  · simp only [explicitCoframe, secondComplexCoord_ofComplexCoords, ContinuousLinearMap.comp_apply, realScalarMul_apply]
    rw [map_ofReal_mul]
    have hr' : (I.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    push_cast; field_simp

end ScaledCoframeBounds
end MonopoleEquations
