import MonopoleEquations.AreaEstimates.DepthParameterBounds
open scoped ContDiff Topology Real
open Set Filter Complex
noncomputable section
namespace MonopoleEquations.GluingParameterBounds
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem isStationaryAfterSix_of_standardHypotheses (P : LengthIndependentData) (h : P.StandardHypotheses) : P.IsStationaryAfterSix := by
  intro t τ B hτ
  have g1 : P.rampedModulus τ = P.baseModulus := (h.coordinateFamilySpec.contDiff_rampedModulus.2 τ).2.1 (by linarith)
  have g2 : P.rampedModulus 6 = P.baseModulus := (h.coordinateFamilySpec.contDiff_rampedModulus.2 6).2.1 (by norm_num)
  have e0 : smoothStep τ = 1 := smoothStep_eq_one_of_one_le (by linarith)
  have e1 : smoothStep (τ - 1) = 1 := smoothStep_eq_one_of_one_le (by linarith)
  have e2 : smoothStep (τ - 2) = 1 := smoothStep_eq_one_of_one_le (by linarith)
  have e3 : smoothStep (τ - 3) = 1 := smoothStep_eq_one_of_one_le (by linarith)
  have e4 : smoothStep (τ - 4) = 1 := smoothStep_eq_one_of_one_le (by linarith)
  have e5 : smoothStep (τ - 5) = 1 := smoothStep_eq_one_of_one_le (by linarith)
  have f0 : smoothStep (6 : ℝ) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have f1 : smoothStep ((6 : ℝ) - 1) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have f2 : smoothStep ((6 : ℝ) - 2) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have f3 : smoothStep ((6 : ℝ) - 3) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have f4 : smoothStep ((6 : ℝ) - 4) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have f5 : smoothStep ((6 : ℝ) - 5) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have hZ : P.complexCoordinate τ B = P.complexCoordinate 6 B := funext fun x => by
    simp only [LengthIndependentData.complexCoordinate, LengthIndependentData.deformedCoordinate, LengthIndependentData.rotationAngle, g1, g2, e2, e4, e5, f2, f4, f5]
  have hU : P.density t τ B = P.density t 6 B := funext fun x => by
    simp only [LengthIndependentData.density, LengthIndependentData.cuspMaxDensity, LengthIndependentData.latticeNeckDensity, LengthIndependentData.deformedCoordinateAtBaseModulus, LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, LengthIndependentData.polePosition, LengthIndependentData.neckPeriod, g1, g2, e1, e2, e3, e4, f1, f2, f3, f4]
  have hα : P.phaseForm τ = P.phaseForm 6 := funext fun x => by
    simp only [LengthIndependentData.phaseForm, g1, g2, e0, f0]
  refine ⟨?_, ?_, ?_⟩
  · simp only [LengthIndependentData.fibreData, hZ, hU, hα]
  · funext j k
    simp only [LengthIndependentData.periodLatticePoint, LengthIndependentData.rotationAngle, g1, g2, e2, e4, e5, f2, f4, f5]
  · intro x
    have hW := h.coordinateFamilySpec.shearedCoordinate_eq_add_angularTwist τ (by linarith) x
    simp only [LengthIndependentData.complexCoordinate, LengthIndependentData.deformedCoordinate, Function.comp_apply]
    rw [hW]
    simp only [LengthIndependentData.collarStretch, LengthIndependentData.rotationAngle, e4, e5, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      add_zero]
    push_cast; ring

end MonopoleEquations.GluingParameterBounds

namespace MonopoleEquations.SurfaceDegenerationHypotheses
theorem lateTimeIndependence_holds : LateTimeIndependence := fun P h => MonopoleEquations.GluingParameterBounds.isStationaryAfterSix_of_standardHypotheses P h
instance instFactLateTimeIndependence : Fact LateTimeIndependence := ⟨lateTimeIndependence_holds⟩
end MonopoleEquations.SurfaceDegenerationHypotheses
