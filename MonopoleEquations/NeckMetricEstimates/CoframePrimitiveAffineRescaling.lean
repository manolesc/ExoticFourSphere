import MonopoleEquations.NeckMetricEstimates.ScaledCoframeCoordinatePrimitive
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

structure LocalChartRegularOnBall (I : ScaledChart) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ I.localChart (ball 0 1)
  fderiv_isInvertible : ∀ ξ ∈ ball (0 : RealFourSpace) 1, (fderiv ℝ I.localChart ξ).IsInvertible

variable {I : ScaledChart} {CB r : ℝ}

def coframePrimitive (I : ScaledChart) (σ : ℝ) (y : RealFourSpace) : RealFourSpace := complexPairToRealFourSpace (((1 : ℝ) : ℂ) * (realFourSpaceToComplexPair y).1 + shiftedPhase I σ (realFourSpaceToComplexPair y).2, I.complexCoordinate (σ, (realFourSpaceToComplexPair y).2))
def chartOffset (I : ScaledChart) : RealFourSpace := complexPairToRealFourSpace ((realFourSpaceToComplexPair I.center).1 + I.phaseMap (I.initialParameter, 0) + ((I.localKappa 0 : ℝ) : ℂ) * Complex.I, 0)
def affineRescaling (I : ScaledChart) (y : RealFourSpace) : RealFourSpace := I.scaling y + chartOffset I

theorem scaling_eq_diagonalCLM : I.scaling = diagonalCLM (I.scale * I.centerHeight) I.scale := rfl

theorem coframePrimitive_localChart_eq_affineRescaling (h : ChartHypotheses I CB r) (σ : ℝ) (y : RealFourSpace) : coframePrimitive I σ (I.localChart y) = affineRescaling I (chartPrimitive I σ y) := by
  have hr : (I.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.scale_eq ▸ h.scale_pos).ne'
  have ha : (I.centerHeight : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (centerHeight_pos h).ne'
  have e : realFourSpaceToComplexPair (I.localChart y) = (((I.scale * I.centerHeight : ℝ) : ℂ) * (realFourSpaceToComplexPair y).1 + centeredPhaseDifference I (realFourSpaceToComplexPair y).2, realScalarMul I.scale (realFourSpaceToComplexPair y).2) := by
    rw [localChart_eq, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  refine ext_complexCoords ?_ ?_
  · rw [coframePrimitive, affineRescaling, scaling_eq_diagonalCLM, map_add, firstComplexCoord_diagonalCLM, chartOffset, firstComplexCoord_eq, firstComplexCoord_eq, firstComplexCoord_eq, realFourSpaceToComplexPair_complexPairToRealFourSpace, realFourSpaceToComplexPair_complexPairToRealFourSpace, e, chartPrimitive, realFourSpaceToComplexPair_complexPairToRealFourSpace]
    simp only [centeredPhaseDifference, rescaledFirstComponent, realScalarMul_apply]
    push_cast; field_simp; ring
  · rw [coframePrimitive, affineRescaling, scaling_eq_diagonalCLM, map_add, secondComplexCoord_diagonalCLM, chartOffset, secondComplexCoord_eq, secondComplexCoord_eq, secondComplexCoord_eq, realFourSpaceToComplexPair_complexPairToRealFourSpace, realFourSpaceToComplexPair_complexPairToRealFourSpace, e, chartPrimitive, realFourSpaceToComplexPair_complexPairToRealFourSpace]
    simp only [rescaledSecondComponent, realScalarMul_apply, add_zero]
    push_cast; field_simp

theorem hasFDerivAt_affineRescaling (y : RealFourSpace) : HasFDerivAt (affineRescaling I) I.scaling y := I.scaling.hasFDerivAt.add_const _

def smoothnessDomain (I : ScaledChart) (σ : ℝ) : Set ℂ := {s | s ∈ ball (0 : ℂ) 1 ∧ IsSmoothNear I.phaseMap (σ, s) ∧ IsSmoothNear I.complexCoordinate (σ, s)}

theorem isOpen_smoothnessDomain (σ : ℝ) : IsOpen (smoothnessDomain I σ) :=
  isOpen_ball.inter (((isOpen_setOf_isSmoothNear).preimage (continuous_const.prodMk continuous_id)).inter
    ((isOpen_setOf_isSmoothNear).preimage (continuous_const.prodMk continuous_id)))

theorem hasFDerivAt_coframePrimitive (h : ChartHypotheses I CB r) {σ : ℝ} {y : RealFourSpace} (hy : secondComplexCoord y ∈ smoothnessDomain I σ) :
    HasFDerivAt (coframePrimitive I σ) ((I.baseChartData σ).coframe 0 y) y := by
  rw [secondComplexCoord_eq] at hy
  have := hasFDerivAt_triangularMap_of_differentiableAt 1 (shiftedPhase I σ) (fun t => I.complexCoordinate (σ, t)) y (differentiableAt_shiftedPhase h hy.1 hy.2.1)
    (hasFDerivAt_partial_snd (q := (σ, (realFourSpaceToComplexPair y).2)) (hy.2.2.self_of_nhds.differentiableAt withTop_top_ne_zero)).differentiableAt
  rw [one_smul] at this
  exact this

theorem contDiffAt_coframePrimitive (h : ChartHypotheses I CB r) {σ : ℝ} {y : RealFourSpace} (hy : secondComplexCoord y ∈ smoothnessDomain I σ) : ContDiffAt ℝ ∞ (coframePrimitive I σ) y := by
  have cH : ContDiffAt ℝ ∞ (shiftedPhase I σ) (secondComplexCoord y) := contDiffAt_shiftedPhase h hy.1 hy.2.1.self_of_nhds
  have cZ : ContDiffAt ℝ ∞ (fun t => I.complexCoordinate (σ, t)) (secondComplexCoord y) := contDiffAt_complexCoordinate_slice hy.2.2.self_of_nhds
  have e : coframePrimitive I σ = fun x => complexPairCLE (((1 : ℝ) : ℂ) * firstComplexCoord x + shiftedPhase I σ (secondComplexCoord x), I.complexCoordinate (σ, secondComplexCoord x)) := by
    funext x; rw [complexPairCLE_apply, firstComplexCoord_eq, secondComplexCoord_eq]; rfl
  rw [e]
  exact (complexPairCLE : (ℂ × ℂ) →L[ℝ] RealFourSpace).contDiff.contDiffAt.comp y
    (((contDiffAt_const.mul firstComplexCoord.contDiff.contDiffAt).add (cH.comp y secondComplexCoord.contDiff.contDiffAt)).prodMk
      (cZ.comp (f := secondComplexCoord) y secondComplexCoord.contDiff.contDiffAt))

end ScaledCoframeBounds
end MonopoleEquations
