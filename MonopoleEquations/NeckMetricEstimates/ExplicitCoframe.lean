import MonopoleEquations.NeckMetricEstimates.ComplexCoordinatesDiagonalMaps
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

theorem hasFDerivAt_triangularMap (a : ℝ) (f g : ℂ → ℂ) (F G : ℂ →L[ℝ] ℂ) (y : RealFourSpace) (hf : HasFDerivAt f F (realFourSpaceToComplexPair y).2)
    (hg : HasFDerivAt g G (realFourSpaceToComplexPair y).2) :
    HasFDerivAt (fun x => complexPairToRealFourSpace ((a : ℂ) * (realFourSpaceToComplexPair x).1 + f (realFourSpaceToComplexPair x).2, g (realFourSpaceToComplexPair x).2))
      (ofComplexCoords (a • firstComplexCoord + F ∘L secondComplexCoord) (G ∘L secondComplexCoord)) y := by
  have h := hasFDerivAt_triangularMap_of_differentiableAt a f g y hf.differentiableAt hg.differentiableAt
  rwa [hf.fderiv, hg.fderiv] at h

def realScalarMul (r : ℝ) : ℂ →L[ℝ] ℂ := r • ContinuousLinearMap.id ℝ ℂ

theorem realScalarMul_apply (r : ℝ) (t : ℂ) : realScalarMul r t = (r : ℂ) * t := by
  simp [realScalarMul, Complex.real_smul]

variable (I : ScaledChart)

def shiftedPhase (σ : ℝ) (t : ℂ) : ℂ := I.phaseMap (σ, t) + ((I.localKappa t : ℝ) : ℂ) * Complex.I

def fderivShiftedPhase (σ : ℝ) (t : ℂ) : ℂ →L[ℝ] ℂ := fderiv ℝ (shiftedPhase I σ) t

def fderivChartCoordinate (σ : ℝ) (t : ℂ) : ℂ →L[ℝ] ℂ := fderiv ℝ (fun y => I.complexCoordinate (σ, y)) t

def scaledSecondCoord (ξ : RealFourSpace) : ℂ := realScalarMul I.scale (realFourSpaceToComplexPair ξ).2

def explicitCoframe (z : ℝ × RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  ofComplexCoords (firstComplexCoord + I.centerHeight⁻¹ • ((fderivShiftedPhase I z.1 (scaledSecondCoord I z.2) - fderivShiftedPhase I I.initialParameter (scaledSecondCoord I z.2)) ∘L secondComplexCoord)) (fderivChartCoordinate I z.1 (scaledSecondCoord I z.2) ∘L secondComplexCoord)

def centeredPhaseDifference (t : ℂ) : ℂ := (realFourSpaceToComplexPair I.center).1 + I.phaseMap (I.initialParameter, 0) + ((I.localKappa 0 : ℝ) : ℂ) * Complex.I - shiftedPhase I I.initialParameter (realScalarMul I.scale t)

theorem localChart_eq : I.localChart = fun ξ => complexPairToRealFourSpace (((I.scale * I.centerHeight : ℝ) : ℂ) * (realFourSpaceToComplexPair ξ).1 + centeredPhaseDifference I (realFourSpaceToComplexPair ξ).2, realScalarMul I.scale (realFourSpaceToComplexPair ξ).2) := by
  funext ξ
  simp only [ScaledChart.localChart, centeredPhaseDifference, shiftedPhase, realScalarMul_apply]
  congr 1
  refine Prod.ext ?_ rfl
  push_cast; ring

theorem snd_realFourSpaceToComplexPair_localChart (ξ : RealFourSpace) : (realFourSpaceToComplexPair (I.localChart ξ)).2 = scaledSecondCoord I ξ := by
  rw [localChart_eq, realFourSpaceToComplexPair_complexPairToRealFourSpace]; rfl

theorem coframe_baseChartData_eq (σ : ℝ) (x : RealFourSpace) :
    (I.baseChartData σ).coframe 0 x = ofComplexCoords (firstComplexCoord + fderivShiftedPhase I σ (realFourSpaceToComplexPair x).2 ∘L secondComplexCoord) (fderivChartCoordinate I σ (realFourSpaceToComplexPair x).2 ∘L secondComplexCoord) := rfl

theorem hasFDerivAt_localChart {ξ : RealFourSpace} (hd : DifferentiableAt ℝ (shiftedPhase I I.initialParameter) (scaledSecondCoord I ξ)) :
    HasFDerivAt I.localChart (ofComplexCoords ((I.scale * I.centerHeight) • firstComplexCoord + (-(fderivShiftedPhase I I.initialParameter (scaledSecondCoord I ξ) ∘L realScalarMul I.scale)) ∘L secondComplexCoord)
      (realScalarMul I.scale ∘L secondComplexCoord)) ξ := by
  rw [localChart_eq]
  refine hasFDerivAt_triangularMap _ _ _ _ _ ξ ?_ (realScalarMul I.scale).hasFDerivAt
  have h1 : HasFDerivAt (fun t => shiftedPhase I I.initialParameter (realScalarMul I.scale t)) (fderivShiftedPhase I I.initialParameter (scaledSecondCoord I ξ) ∘L realScalarMul I.scale) (realFourSpaceToComplexPair ξ).2 :=
    HasFDerivAt.comp (realFourSpaceToComplexPair ξ).2 (hd.hasFDerivAt : HasFDerivAt (shiftedPhase I I.initialParameter) _ (realScalarMul I.scale (realFourSpaceToComplexPair ξ).2))
      (realScalarMul I.scale).hasFDerivAt
  exact h1.const_sub ((realFourSpaceToComplexPair I.center).1 + I.phaseMap (I.initialParameter, 0) + ((I.localKappa 0 : ℝ) : ℂ) * Complex.I)

theorem scaledCoframe_eq_explicitCoframe_of_differentiableAt {z : ℝ × RealFourSpace} (hr : 0 < I.scale) (ha : 0 < I.centerHeight) (hd : DifferentiableAt ℝ (shiftedPhase I I.initialParameter) (scaledSecondCoord I z.2)) :
    I.scaledCoframe z = explicitCoframe I z := by
  have hD := (hasFDerivAt_localChart I hd).fderiv
  have hr' : (I.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have ha' : (I.centerHeight : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  simp only [ScaledChart.scaledCoframe]
  rw [hD, coframe_baseChartData_eq, snd_realFourSpaceToComplexPair_localChart]
  change diagonalCLM (I.scale * I.centerHeight)⁻¹ I.scale⁻¹ ∘L _ ∘L _ = _
  refine clm_ext_complexCoords (fun v => ?_) (fun v => ?_)
  · simp only [explicitCoframe, ContinuousLinearMap.comp_apply, firstComplexCoord_diagonalCLM, firstComplexCoord_ofComplexCoords, secondComplexCoord_ofComplexCoords, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply, realScalarMul_apply]
    have e1 : (fderivShiftedPhase I z.1 (scaledSecondCoord I z.2)) ((I.scale : ℂ) * secondComplexCoord v) = (I.scale : ℝ) • (fderivShiftedPhase I z.1 (scaledSecondCoord I z.2)) (secondComplexCoord v) := by
      rw [← map_smul, Complex.real_smul]
    have e2 : (fderivShiftedPhase I I.initialParameter (scaledSecondCoord I z.2)) ((I.scale : ℂ) * secondComplexCoord v) = (I.scale : ℝ) • (fderivShiftedPhase I I.initialParameter (scaledSecondCoord I z.2)) (secondComplexCoord v) := by
      rw [← map_smul, Complex.real_smul]
    rw [e1, e2]
    simp only [Complex.real_smul]
    push_cast
    field_simp
    ring
  · simp only [explicitCoframe, ContinuousLinearMap.comp_apply, secondComplexCoord_diagonalCLM, firstComplexCoord_ofComplexCoords, secondComplexCoord_ofComplexCoords, realScalarMul_apply]
    have e1 : (fderivChartCoordinate I z.1 (scaledSecondCoord I z.2)) ((I.scale : ℂ) * secondComplexCoord v) = (I.scale : ℝ) • (fderivChartCoordinate I z.1 (scaledSecondCoord I z.2)) (secondComplexCoord v) := by
      rw [← map_smul, Complex.real_smul]
    rw [e1, Complex.real_smul]
    push_cast
    field_simp

end ScaledCoframeBounds
end MonopoleEquations
