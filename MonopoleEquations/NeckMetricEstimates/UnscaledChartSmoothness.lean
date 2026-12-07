import MonopoleEquations.NeckMetricEstimates.AdmissibleScaleConditions
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ChartRescaling
open MonopoleEquations.BubbleGluing IsSmoothNearCalculus UniformDerivBoundsComposition

def complexPairToRealFourSpaceCLM : (ℂ × ℂ) →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap ComplexStructureNormalizer.complexPairLinearEquiv.toLinearMap
theorem complexPairToRealFourSpaceCLM_apply (z : ℂ × ℂ) : complexPairToRealFourSpaceCLM z = complexPairToRealFourSpace z := rfl

def baseCoordinateShift (I : ScaledChart) (y : ℂ) : ℂ := (I.phaseMap (I.initialParameter, y) - I.phaseMap (I.initialParameter, 0)) + ((I.localKappa y - I.localKappa 0 : ℝ) : ℂ) * Complex.I

theorem unscaledChart_eq (I : ScaledChart) (ζ : RealFourSpace) :
    unscaledChart I ζ = complexPairToRealFourSpace ((realFourSpaceToComplexPair I.center).1 + (I.centerHeight : ℂ) * (realFourSpaceToComplexPair ζ).1 - baseCoordinateShift I (realFourSpaceToComplexPair ζ).2, (realFourSpaceToComplexPair ζ).2) := by
  simp only [unscaledChart, baseCoordinateShift]; congr 2; ring

def chartLeftInverse (I : ScaledChart) (x : RealFourSpace) : RealFourSpace :=
  complexPairToRealFourSpace (((realFourSpaceToComplexPair x).1 - (realFourSpaceToComplexPair I.center).1 + baseCoordinateShift I (realFourSpaceToComplexPair x).2) / (I.centerHeight : ℂ), (realFourSpaceToComplexPair x).2)

theorem chartLeftInverse_unscaledChart (I : ScaledChart) (h : I.centerHeight ≠ 0) (ζ : RealFourSpace) : chartLeftInverse I (unscaledChart I ζ) = ζ := by
  rw [unscaledChart_eq, chartLeftInverse, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have : (I.centerHeight : ℂ) ≠ 0 := by exact_mod_cast h
  have e : (realFourSpaceToComplexPair I.center).1 + ↑I.centerHeight * (realFourSpaceToComplexPair ζ).1 - baseCoordinateShift I (realFourSpaceToComplexPair ζ).2 - (realFourSpaceToComplexPair I.center).1 + baseCoordinateShift I (realFourSpaceToComplexPair ζ).2 =
      ↑I.centerHeight * (realFourSpaceToComplexPair ζ).1 := by ring
  rw [e, mul_div_cancel_left₀ _ this]
  exact complexPairToRealFourSpace_realFourSpaceToComplexPair ζ

variable {κ A CB : ℝ} {I : ScaledChart}

theorem contDiffAt_baseCoordinateShift (hB : BaseConditions κ A CB I) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) : ContDiffAt ℝ ∞ (baseCoordinateShift I) y := by
  have h1 : ContDiffAt ℝ ∞ (fun y => I.phaseMap (I.initialParameter, y)) y :=
    (contDiffAt_of_isSmoothNear (hB.isAdaptedChart.jetBound.2.1 (I.initialParameter, y) ⟨hB.initialParameter_mem, hy⟩).1).comp y (contDiff_const.prodMk contDiff_id).contDiffAt
  have h2 : ContDiffAt ℝ ∞ I.localKappa y := hB.isAdaptedChart.contDiffOn_shear.contDiffAt (isOpen_ball.mem_nhds hy)
  have h3 : ContDiffAt ℝ ∞ (fun y => ((I.localKappa y - I.localKappa 0 : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.comp_contDiffAt y (h2.sub contDiffAt_const)
  exact (h1.sub contDiffAt_const).add (h3.mul contDiffAt_const)

theorem contDiffAt_unscaledChart (hB : BaseConditions κ A CB I) {ζ : RealFourSpace} (hζ : (realFourSpaceToComplexPair ζ).2 ∈ ball (0 : ℂ) 1) : ContDiffAt ℝ ∞ (unscaledChart I) ζ := by
  have e : unscaledChart I = fun ζ => complexPairToRealFourSpaceCLM ((realFourSpaceToComplexPair I.center).1 + (I.centerHeight : ℂ) * firstComplexCoord ζ - baseCoordinateShift I (secondComplexCoord ζ), secondComplexCoord ζ) := by
    funext ζ; rw [unscaledChart_eq, complexPairToRealFourSpaceCLM_apply, firstComplexCoord_apply, secondComplexCoord_apply]
  rw [e]
  have hg : ContDiffAt ℝ ∞ (fun ζ => baseCoordinateShift I (secondComplexCoord ζ)) ζ :=
    (contDiffAt_baseCoordinateShift hB (by rwa [secondComplexCoord_apply])).comp ζ secondComplexCoord.contDiff.contDiffAt
  refine complexPairToRealFourSpaceCLM.contDiff.comp_contDiffAt ζ (ContDiffAt.prodMk ?_ secondComplexCoord.contDiff.contDiffAt)
  exact (contDiffAt_const.add (contDiffAt_const.mul firstComplexCoord.contDiff.contDiffAt)).sub hg

theorem contDiffAt_chartLeftInverse (hB : BaseConditions κ A CB I) {x : RealFourSpace} (hx : (realFourSpaceToComplexPair x).2 ∈ ball (0 : ℂ) 1) : ContDiffAt ℝ ∞ (chartLeftInverse I) x := by
  have e : chartLeftInverse I = fun x => complexPairToRealFourSpaceCLM ((firstComplexCoord x - (realFourSpaceToComplexPair I.center).1 + baseCoordinateShift I (secondComplexCoord x)) / (I.centerHeight : ℂ), secondComplexCoord x) := by
    funext x; rw [chartLeftInverse, complexPairToRealFourSpaceCLM_apply, firstComplexCoord_apply, secondComplexCoord_apply]
  rw [e]
  have hg : ContDiffAt ℝ ∞ (fun x => baseCoordinateShift I (secondComplexCoord x)) x :=
    (contDiffAt_baseCoordinateShift hB (by rwa [secondComplexCoord_apply])).comp x secondComplexCoord.contDiff.contDiffAt
  refine complexPairToRealFourSpaceCLM.contDiff.comp_contDiffAt x (ContDiffAt.prodMk ?_ secondComplexCoord.contDiff.contDiffAt)
  exact ((firstComplexCoord.contDiff.contDiffAt.sub contDiffAt_const).add hg).div_const _

theorem contDiffAt_baseMapLift (hB : BaseConditions κ A CB I) {x : RealFourSpace} (hx : (realFourSpaceToComplexPair x).2 ∈ ball (0 : ℂ) 1) :
    ContDiffAt ℝ ∞ (BubblingData.baseMapLift I.complexChart) x := by
  obtain ⟨G, h, -, -, -, hψ, -⟩ := hB.isAdaptedChart.carriesHolomorphicallyAt I.initialParameter hB.initialParameter_mem _ hx
  have e : BubblingData.baseMapLift I.complexChart = fun x => complexPairToRealFourSpaceCLM (firstComplexCoord x, I.complexChart (secondComplexCoord x)) := by
    funext x; rw [BubblingData.baseMapLift, complexPairToRealFourSpaceCLM_apply, firstComplexCoord_apply, secondComplexCoord_apply]
  rw [e]
  refine complexPairToRealFourSpaceCLM.contDiff.comp_contDiffAt x (ContDiffAt.prodMk firstComplexCoord.contDiff.contDiffAt ?_)
  exact (contDiffAt_of_isSmoothNear (by rwa [secondComplexCoord_apply])).comp x secondComplexCoord.contDiff.contDiffAt

theorem contDiffAt_liftedUnscaledChart (hB : BaseConditions κ A CB I) {ζ : RealFourSpace} (hζ : (realFourSpaceToComplexPair ζ).2 ∈ ball (0 : ℂ) 1) : ContDiffAt ℝ ∞ (liftedUnscaledChart I) ζ := by
  have h2 : (realFourSpaceToComplexPair (unscaledChart I ζ)).2 ∈ ball (0 : ℂ) 1 := by rwa [unscaledChart_eq, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  exact (contDiffAt_baseMapLift hB h2).comp ζ (contDiffAt_unscaledChart hB hζ)

end MonopoleEquations.ChartRescaling
