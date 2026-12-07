import MonopoleEquations.QuasiCharts.LogConformalFactorDerivBounds
open scoped ContDiff
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
open CoshWeights

theorem isModelMetric : IsModelMetric where
  contDiff := ⟨contDiff_radialCutoff, contDiff_coshReWeight, contDiff_coshImWeight, contDiffOn_logConformalFactor⟩
  even z := ⟨by simp [logConformalFactor, radialCutoff_neg], by simp [coshReWeight, radialCutoff_neg], by simp [coshImWeight, radialCutoff_neg]⟩
  eq_of_norm_le_half z h := ⟨by simp [coshReWeight, radialCutoff_eq_one_of_norm_le h], by simp [coshImWeight, radialCutoff_eq_one_of_norm_le h], by simp [logConformalFactor, radialCutoff_eq_one_of_norm_le h]⟩
  eq_of_one_le_norm z h := ⟨logConformalFactor_eq_zero_of_one_le_norm h, coshReWeight_eq_cosh_re_of_one_le_norm h, coshImWeight_eq_cosh_im_of_one_le_norm h⟩
  cosh_bounds z := ⟨one_le_coshReWeight z, coshReWeight_le_cosh_re z, cosh_re_le_two_mul_coshReWeight z, one_le_coshImWeight z, coshImWeight_le_cosh_im z, cosh_im_le_two_mul_coshImWeight z, logConformalFactor_nonneg z⟩
  norm_iteratedFDeriv_le_of_le_norm c j hc := exists_bound_iteratedFDeriv_logConformalFactor_logWeights c j hc
  exists_clm_eq_projection := ⟨evenCoordsToComplexCLM, evenCoordsToComplexCLM_apply, norm_evenCoordsToComplexCLM_le_one, evenCoordsToComplex_complexToEvenCoords⟩

instance instFactIsModelMetric : Fact IsModelMetric := ⟨isModelMetric⟩

end TubeModelGeometry
end MonopoleEquations
