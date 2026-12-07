import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.DeformationRemainderPart
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace NormalizedDeformationOperator
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def firstOrderPart (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) : DeformationTarget :=
  slowWeight z • (lengthScale z • ∑ i, symbol i (fderiv ℝ u z (coordDirection i)) + lengthScale z • ∑ j, symbol j ((fieldInfinitesimalAction (D.basePotential s z j) +
      fieldDiagonal (partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j) (partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j) (partialLogDeriv (modelWeight 0) z j)) (u z)) +
      D.fiberDirectionPart s z (u z) + D.remainderPart s z (u z))

section
variable (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (u : ℂ → FieldSpace)
include hD

theorem normalizingMap_deformationFirstOrderPart_fst_fst [Fact LinearizationCoordFormulas] [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] [Fact ScaleFunctionsProperties] {z : ℂ}
    (hz : z ∈ originComplement) (hu : DifferentiableAt ℝ u z) :
    (normalizingMap D s z (deformationFirstOrderPart (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.variation s u) z)).fst.fst = (firstOrderPart D s u z).fst.fst := by
  obtain ⟨hc, ha1, ha3, hph⟩ := referenceConfigurationAt_components D hD s hz
  have hv := differentiableAt_variation D hD s u hz hu
  obtain ⟨-, -, hL, -⟩ := (Fact.out : LinearizationCoordFormulas) (D.warpedMetricAt s) originComplement (warpedMetricAt_isSmoothPositiveOn D hD s) D.couplings (D.referenceConfigurationAt s) (D.variation s u) z hz hc hv
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, -, -⟩ := deriv_components_variation D hD s u hz hu
  obtain ⟨f1, f2, f3, f4, -⟩ := components_variation D hD s u
  obtain ⟨l1', l2', l3', l4', -, -⟩ := deriv_logWarps D hD s hz
  have hX := congrArg (fun w => (Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z))⁻¹ • w) hL
  simp only [inv_smul_smul₀ (Real.exp_pos _).ne'] at hX
  rw [normalizingMap_fst_fst, hX]
  simp only [adjointCovDerivRe, adjointCovDerivIm, e1, e2, e3, e4, l1', l2', l3', l4']
  rw [f1, f2, f3, f4]
  simp only [firstOrderPart, remainderPart_eq D hD s hz, CouplingPath.fiberDirectionPart, CouplingPath.basePotential, symbol, mkDeformationCLM, mkFieldCLM, connectionComponent, spinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd, fieldInfinitesimalAction, fieldDiagonal,
    Fin.sum_univ_two, coordDirection, map_add, map_smul, map_neg, map_sub, smul_add, bracket_couplingScale, couplingScale_invSqrtTwiceCoupling_sqrtTwiceCoupling D hD,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  simp
  simp only [l1', l2', l3', l4', exp_two_mul_eq_mul_self]
  simp only [derivAlongReal, derivAlongImag]
  have hna : D.baseConnectionDualWeight s z = slowWeight z * lengthScale z ^ D.coneExponentAt s / D.baseConnectionWeight s z := by
    rw [← (dualWeight_mul_weight D s z).1]; field_simp [(weights_differentiableAt_and_ne_zero D hD s hz).2.2.2.ne']
  have hK := lengthScale_rpow_coneExponentAt D hD s z
  have e0 := Real.exp_pos ((D.warpedMetricAt s).logConformalFactor z)
  have wa0 := (weights_differentiableAt_and_ne_zero D hD s hz).2.2.2
  have r0 := slowWeight_pos z
  have l0 := lengthScale_pos z
  rw [hna]
  simp only [connectionVariationWeight]
  rcases doubledLengthScale_eq_one_or_cutoff_eq_one z with hl | hch
  · obtain ⟨h1, h2, -, -, -, -⟩ := weights_eq_common_of_doubledLengthScale_eq_one D s hl
    have wb0 : D.commonWeight s z ≠ 0 := h1 ▸ wa0.ne'
    rw [h1, h2]
    match_scalars <;> (try rw [hK]) <;> field_simp <;> ring
  · rw [ha1, ha3, hch]
    simp only [sub_self, zero_mul, zero_div, zero_smul, map_zero, ContinuousLinearMap.zero_apply, smul_zero,
      add_zero, zero_add, sub_zero, neg_zero]
    match_scalars <;> (try rw [hK]) <;> field_simp <;> ring

end
end NormalizedDeformationOperator
end MonopoleEquations
