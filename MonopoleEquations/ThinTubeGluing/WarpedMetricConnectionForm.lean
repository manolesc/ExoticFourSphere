import MonopoleEquations.ThinTubeGluing.WarpedMetricOutsideDisc
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricOutsideDisc
open PlanarFieldEquations

variable [Fact WarpedFrameFormulas] [Fact InterpolatedMetricFamilyProperties] {x : RealFourSpace}

theorem logConformalFactor_warpedMetric_zero_eq_zero (hx : planeComplexCoord x ∈ outsideUnitDisc) : (warpedMetric 0).logConformalFactor (planeComplexCoord x) = 0 := by
  rw [(warpedMetric_zero_eq_of_mem_outsideUnitDisc hx).1]; rfl

theorem structureCoeff_warpedMetric_zero_eq (hx : planeComplexCoord x ∈ outsideUnitDisc) (i j k : Fin 4) : (warpedMetric 0).orthonormalFrame.structureCoeff i j k x =
    (![![![0, 0, 0, 0], ![0, -Real.tanh (planeComplexCoord x).re, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![0, Real.tanh (planeComplexCoord x).re, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -Real.tanh (planeComplexCoord x).im]],
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, Real.tanh (planeComplexCoord x).im], ![0, 0, 0, 0]]] i j k : ℝ) := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := derivAlong_warpedMetric_zero hx
  rw [((Fact.out : WarpedFrameFormulas) (warpedMetric 0) outsideUnitDisc warpedMetric_zero_isSmoothPositiveOn).2.2.2 x hx |>.2.2.2.1 i j k, d1, d2, d3, d4, d5, d6, logConformalFactor_warpedMetric_zero_eq_zero hx]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

theorem connectionCoeff_warpedMetric_zero_eq (hx : planeComplexCoord x ∈ outsideUnitDisc) (i j k : Fin 4) : (warpedMetric 0).orthonormalFrame.connectionCoeff i j k x =
    Real.tanh (planeComplexCoord x).re * ((if i = 1 ∧ j = 0 ∧ k = 1 then 1 else 0) - (if i = 1 ∧ j = 1 ∧ k = 0 then 1 else 0)) +
    Real.tanh (planeComplexCoord x).im * ((if i = 3 ∧ j = 2 ∧ k = 3 then 1 else 0) - (if i = 3 ∧ j = 3 ∧ k = 2 then 1 else 0)) := by
  simp only [Frame.connectionCoeff, structureCoeff_warpedMetric_zero_eq hx]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> ring

theorem selfDualConnectionForm_warpedMetric_zero_eq (hx : planeComplexCoord x ∈ outsideUnitDisc) (i : Fin 4) : (warpedMetric 0).orthonormalFrame.selfDualConnectionForm x i =
    (![0, Real.tanh (planeComplexCoord x).re / 2, 0, Real.tanh (planeComplexCoord x).im / 2] i : ℝ) • imaginaryUnits 0 := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := derivAlong_warpedMetric_zero hx
  rw [((Fact.out : WarpedFrameFormulas) (warpedMetric 0) outsideUnitDisc warpedMetric_zero_isSmoothPositiveOn).2.2.2 x hx |>.2.2.2.2 i, d1, d2, d3, d4, d5, d6, logConformalFactor_warpedMetric_zero_eq_zero hx]
  fin_cases i <;> ext <;> simp [imaginaryUnits] <;> ring

theorem connectionFormICoeff_warpedMetric_zero_eq (hx : planeComplexCoord x ∈ outsideUnitDisc) : (warpedMetric 0).orthonormalFrame.connectionFormICoeff x =
    WithLp.toLp 2 ![0, Real.tanh (planeComplexCoord x).re / 2, 0, Real.tanh (planeComplexCoord x).im / 2] := by
  ext i
  simp only [Frame.connectionFormICoeff, selfDualConnectionForm_warpedMetric_zero_eq hx]
  fin_cases i <;> simp [imaginaryUnits]

theorem connectionFormJKPart_warpedMetric_zero_eq_zero (hx : planeComplexCoord x ∈ outsideUnitDisc) : (warpedMetric 0).orthonormalFrame.connectionFormJKPart x = 0 := by
  ext i : 1
  simp only [Frame.connectionFormJKPart, Frame.connectionFormICoeff, selfDualConnectionForm_warpedMetric_zero_eq hx]
  fin_cases i <;> ext <;> simp [imaginaryUnits]

theorem directionalDeriv_warpedMetric_zero_comp_complexCoord (hx : planeComplexCoord x ∈ outsideUnitDisc) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A)
    (hf : DifferentiableAt ℝ f (planeComplexCoord x)) :
    (warpedMetric 0).orthonormalFrame.directionalDeriv 0 (fun y => f (planeComplexCoord y)) x = derivAlongReal f (planeComplexCoord x) ∧ (warpedMetric 0).orthonormalFrame.directionalDeriv 1 (fun y => f (planeComplexCoord y)) x = 0 ∧
    (warpedMetric 0).orthonormalFrame.directionalDeriv 2 (fun y => f (planeComplexCoord y)) x = derivAlongImag f (planeComplexCoord x) ∧ (warpedMetric 0).orthonormalFrame.directionalDeriv 3 (fun y => f (planeComplexCoord y)) x = 0 := by
  have h := ((Fact.out : WarpedFrameFormulas) (warpedMetric 0) outsideUnitDisc warpedMetric_zero_isSmoothPositiveOn).2.2.2 x hx |>.2.2.1 A f hf
  simp only [logConformalFactor_warpedMetric_zero_eq_zero hx, neg_zero, Real.exp_zero, one_smul] at h
  exact h

end WarpedMetricOutsideDisc
end MonopoleEquations
