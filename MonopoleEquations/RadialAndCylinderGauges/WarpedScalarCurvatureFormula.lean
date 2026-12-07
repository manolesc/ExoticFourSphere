import MonopoleEquations.RadialAndCylinderGauges.WarpedMetricConnectionCoeffDerivatives
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace WarpedScalarCurvature
open PlanarFieldEquations

variable {m : WarpedMetric} {U : Set ℂ} {z : ℂ}

theorem scalarCurvature_eq_metricFirstDerivs [Fact WarpedFrameFormulas] (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U) :
    m.scalarCurvature z = -2 * Real.exp (-m.logConformalFactor z) ^ 2 *
      (fderiv ℝ (metricFirstDerivs m 0) z 1 + fderiv ℝ (metricFirstDerivs m 1) z Complex.I + metricFirstDerivs m 2 z ^ 2 + metricFirstDerivs m 2 z * metricFirstDerivs m 4 z +
        fderiv ℝ (metricFirstDerivs m 2) z 1 + metricFirstDerivs m 3 z ^ 2 + metricFirstDerivs m 3 z * metricFirstDerivs m 5 z + fderiv ℝ (metricFirstDerivs m 3) z Complex.I +
        metricFirstDerivs m 4 z ^ 2 + fderiv ℝ (metricFirstDerivs m 4) z 1 + metricFirstDerivs m 5 z ^ 2 + fderiv ℝ (metricFirstDerivs m 5) z Complex.I) := by
  obtain ⟨he, hpl, hpz, hx⟩ := (Fact.out : WarpedFrameFormulas) m U hm
  have hxz : planeComplexCoord (complexEmbedding z) = z := hpl z
  have hxO : complexEmbedding z ∈ planeComplexCoord ⁻¹' U := by simp only [Set.mem_preimage, hxz, hz]
  have hO : IsOpen (planeComplexCoord ⁻¹' U) := hm.isOpen.preimage hpz.continuous
  set E := Real.exp (-m.logConformalFactor z)
  set A : Fin 6 → ℝ := fun r => metricFirstDerivs m r z
  set B : Fin 6 → ℝ := fun r => fderiv ℝ (metricFirstDerivs m r) z 1
  set C : Fin 6 → ℝ := fun r => fderiv ℝ (metricFirstDerivs m r) z Complex.I
  have hc : ∀ y, planeComplexCoord y ∈ U → ∀ a b c, m.orthonormalFrame.structureCoeff a b c y =
      Real.exp (-m.logConformalFactor (planeComplexCoord y)) * structureCoeffs (fun r => metricFirstDerivs m r (planeComplexCoord y)) a b c := by
    intro y hy a b c
    rw [(hx y hy).2.2.2.1 a b c]
    rfl
  have hL : ∀ y, planeComplexCoord y ∈ U → ∀ a b c, m.orthonormalFrame.connectionCoeff a b c y = metricConnectionCoeff m a b c (planeComplexCoord y) := by
    intro y hy a b c
    simp only [Frame.connectionCoeff, hc y hy, metricConnectionCoeff, connectionCoeffs]
    ring
  have hcx : ∀ a b c, m.orthonormalFrame.structureCoeff a b c (complexEmbedding z) = E * structureCoeffs A a b c := by
    intro a b c; rw [hc _ (hxz ▸ hz), hxz]
  have hLx : ∀ a b c, m.orthonormalFrame.connectionCoeff a b c (complexEmbedding z) = E * connectionCoeffs A a b c := by
    intro a b c; rw [hL _ (hxz ▸ hz), hxz]; rfl
  have hd : ∀ i a b c, m.orthonormalFrame.directionalDeriv i (m.orthonormalFrame.connectionCoeff a b c) (complexEmbedding z) =
      (![E * (-(A 0) * (E * connectionCoeffs A a b c) + E * connectionCoeffs B a b c), 0,
        E * (-(A 1) * (E * connectionCoeffs A a b c) + E * connectionCoeffs C a b c), 0] : Fin 4 → ℝ) i := by
    intro i a b c
    rw [Frame.directionalDeriv_congr (f := m.orthonormalFrame.connectionCoeff a b c) (g := fun y => metricConnectionCoeff m a b c (planeComplexCoord y))
      (Filter.eventually_of_mem (hO.mem_nhds hxO) fun y hy => hL y hy a b c)]
    have hdf := (hx (complexEmbedding z) (hxz ▸ hz)).2.2.1 ℝ (metricConnectionCoeff m a b c) (hxz ▸ differentiableAt_metricConnectionCoeff hm hz a b c)
    rw [hxz] at hdf
    have e0 : m.orthonormalFrame.directionalDeriv 0 (fun y => metricConnectionCoeff m a b c (planeComplexCoord y)) (complexEmbedding z) =
        E * (-(A 0) * (E * connectionCoeffs A a b c) + E * connectionCoeffs B a b c) := by
      rw [hdf.1, smul_eq_mul, derivAlongReal, fderiv_metricConnectionCoeff_apply hm hz]
      rfl
    have e2 : m.orthonormalFrame.directionalDeriv 2 (fun y => metricConnectionCoeff m a b c (planeComplexCoord y)) (complexEmbedding z) =
        E * (-(A 1) * (E * connectionCoeffs A a b c) + E * connectionCoeffs C a b c) := by
      rw [hdf.2.2.1, smul_eq_mul, derivAlongImag, fderiv_metricConnectionCoeff_apply hm hz]
      rfl
    fin_cases i
    exacts [e0, hdf.2.1, e2, hdf.2.2.2]
  have hr := fun i j k l => (Fact.out : CurvatureOfInducedConnections).curvatureTensor_eq_connectionCoeff he (complexEmbedding z) hxO i j k l
  rw [← sum_curvature_connectionCoeffs_eq E A B C]
  show m.orthonormalFrame.scalarCurvature (complexEmbedding z) = _
  simp only [Frame.scalarCurvature, Frame.contractedCurvature, hr, hd, hLx, hcx]

end WarpedScalarCurvature
end MonopoleEquations
