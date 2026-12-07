import MonopoleEquations.WeightedAnalysis.TanhCoefficientBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelOperatorWeights

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] {D : CouplingPath} (hD : D.IsAdmissible)
include hD
theorem contDiff_torusVector_exponentsAt : ContDiff ℝ ∞ (fun s => torusVector (D.path.exponentsAt s)) := by
  have h := fun i : Fin 4 => (contDiff_apply ℝ ℝ i).comp (contDiff_path_exponentsAt hD)
  unfold torusVector
  exact ((((h 0).smul contDiff_const).add ((h 1).smul contDiff_const)).add ((h 2).smul contDiff_const)).add
    ((h 3).smul contDiff_const)
theorem isScaledDerivBoundedFamily_smul_basePotential_zero : IsScaledDerivBoundedFamily 0 (fun s z => lengthScale z • D.basePotential s z 0) := by
  refine isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_smul_of_zero (isScaledDerivBoundedFamily_const (isScaledDerivBounded_lengthScale_mul_cutoff_mul_div_sq Complex.imCLM (by simpa using isScaledDerivBounded_im_div_norm)))
    (isScaledDerivBoundedFamily_zero_of_contDiff (contDiff_torusVector_exponentsAt hD))) fun s z hz => ?_
  show _ = lengthScale z • potentialRe (warpedMetric (D.path.tauAt s)) (referenceConfiguration (D.path.tauAt s) (D.path.exponentsAt s)) z
  rw [(referenceConfiguration_components_warpedMetric (tauAt_mem_Icc_and_coneExponentAt_bounds hD s).1 (D.path.exponentsAt s) hz).1, smul_smul]
  congr 1; simp; ring
theorem isScaledDerivBoundedFamily_smul_basePotential_one : IsScaledDerivBoundedFamily 0 (fun s z => lengthScale z • D.basePotential s z 1) := by
  refine isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_smul_of_zero (isScaledDerivBoundedFamily_const ((isScaledDerivBounded_lengthScale_mul_cutoff_mul_div_sq Complex.reCLM (by simpa using isScaledDerivBounded_re_div_norm)).smul (-1)))
    (isScaledDerivBoundedFamily_zero_of_contDiff (contDiff_torusVector_exponentsAt hD))) fun s z hz => ?_
  show _ = lengthScale z • potentialIm (warpedMetric (D.path.tauAt s)) (referenceConfiguration (D.path.tauAt s) (D.path.exponentsAt s)) z
  rw [(referenceConfiguration_components_warpedMetric (tauAt_mem_Icc_and_coneExponentAt_bounds hD s).1 (D.path.exponentsAt s) hz).2.1, smul_smul]
  congr 1; simp; ring
theorem isScaledDerivBoundedFamily_smul_basePotential (j : Fin 2) : IsScaledDerivBoundedFamily 0 (fun s z => lengthScale z • D.basePotential s z j) := by
  fin_cases j
  · exact isScaledDerivBoundedFamily_smul_basePotential_zero hD
  · exact isScaledDerivBoundedFamily_smul_basePotential_one hD
theorem isScaledDerivBoundedFamily_firstFiberPotential : IsScaledDerivBoundedFamily 0 (fun s => firstFiberPotential (D.referenceConfigurationAt s)) :=
  isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_const (isScaledDerivBounded_zero_smul isScaledDerivBounded_one_sub_cutoff_mul_tanh_re (isScaledDerivBounded_const diagonalBasisSum))) fun s z hz =>
    ((referenceConfiguration_components_warpedMetric (tauAt_mem_Icc_and_coneExponentAt_bounds hD s).1 (D.path.exponentsAt s) hz).2.2.1).symm
theorem isScaledDerivBoundedFamily_secondFiberPotential : IsScaledDerivBoundedFamily 0 (fun s => secondFiberPotential (D.referenceConfigurationAt s)) :=
  isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_const (isScaledDerivBounded_zero_smul isScaledDerivBounded_one_sub_cutoff_mul_tanh_im (isScaledDerivBounded_const diagonalBasisSum))) fun s z hz =>
    ((referenceConfiguration_components_warpedMetric (tauAt_mem_Icc_and_coneExponentAt_bounds hD s).1 (D.path.exponentsAt s) hz).2.2.2).symm
end

section
variable [Fact FieldComponentProperties]
theorem symmetricModelPart_eq (D : CouplingPath) (s : ℝ) (z : ℂ) : D.symmetricModelPart s z = ∑ j, (symbol j ∘L fieldInfinitesimalAction (lengthScale z • D.basePotential s z j) +
    symbol j ∘L fieldDiagonal (lengthScale z * partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j) (lengthScale z * partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j)
      (lengthScale z * partialLogDeriv (modelWeight 0) z j)) + (lengthScale z ^ D.coneExponentAt s * (1 - diskCutoff z)) • D.massTerm := by
  simp only [CouplingPath.symmetricModelPart]
  congr 1
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [fieldInfinitesimalAction_smul, fieldDiagonal_mul_left, ← ContinuousLinearMap.comp_add, ← smul_add, ContinuousLinearMap.comp_smul]
end

theorem isScaledDerivBounded_lengthScale_mul_partialLogDeriv [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] {m : ℂ → ℝ} (hm : IsWeight m) (j : Fin 2) :
    IsScaledDerivBounded 0 (fun z => lengthScale z * partialLogDeriv m z j) :=
  isScaledDerivBounded_congr (isScaledDerivBounded_lengthScale_mul_logDeriv hm j) fun z _ => by simp only [partialLogDeriv]; ring

theorem isScaledDerivBoundedFamily_symmetricModelPart [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] {D : CouplingPath}
    (hD : D.IsAdmissible) : IsScaledDerivBoundedFamily 0 D.symmetricModelPart := by
  obtain ⟨Ldiag, hdiag⟩ := exists_continuousLinearMap_eq_fieldDiagonal
  obtain ⟨LR, hLR⟩ := exists_continuousLinearMap_eq_fieldInfinitesimalAction
  have hA : ∀ j, IsScaledDerivBoundedFamily 0 (fun s z => symbol j ∘L fieldInfinitesimalAction (lengthScale z • D.basePotential s z j)) := fun j =>
    isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_clm_comp ((ContinuousLinearMap.compL ℝ FieldSpace FieldSpace DeformationTarget (symbol j)) ∘L LR) (isScaledDerivBoundedFamily_smul_basePotential hD j))
      fun s z _ => by simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.compL_apply, hLR]
  have hDg : ∀ j, IsScaledDerivBoundedFamily 0 (fun (s : ℝ) z => symbol j ∘L fieldDiagonal (lengthScale z * partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j)
      (lengthScale z * partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j) (lengthScale z * partialLogDeriv (modelWeight 0) z j)) := fun j =>
    isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_const (isScaledDerivBounded_clm_comp ((ContinuousLinearMap.compL ℝ FieldSpace FieldSpace DeformationTarget (symbol j)) ∘L Ldiag)
      (isScaledDerivBounded_prodMk (isScaledDerivBounded_lengthScale_mul_partialLogDeriv (isWeight_modelWeight (1 / 10 - 1 / 2)) j) (isScaledDerivBounded_prodMk (isScaledDerivBounded_lengthScale_mul_partialLogDeriv (isWeight_modelWeight (1 / 2 - 1 / 10)) j)
        (isScaledDerivBounded_lengthScale_mul_partialLogDeriv (isWeight_modelWeight 0) j)))))
      fun s z _ => by simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.compL_apply, hdiag]
  have hM : IsScaledDerivBoundedFamily 0 (fun s z => (lengthScale z ^ D.coneExponentAt s * (1 - diskCutoff z)) • D.massTerm) :=
    isScaledDerivBoundedFamily_smul_of_zero (isScaledDerivBoundedFamily_mul (isScaledDerivBoundedFamily_lengthScale_rpow_coneExponentAt hD) (isScaledDerivBoundedFamily_const isScaledDerivBounded_one_sub_cutoff)) (isScaledDerivBoundedFamily_const (isScaledDerivBounded_const D.massTerm))
  have hsum := isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add (hA 0) (hDg 0)) (isScaledDerivBoundedFamily_add (hA 1) (hDg 1))) hM
  refine isScaledDerivBoundedFamily_congr hsum fun s z _ => ?_
  rw [symmetricModelPart_eq, Fin.sum_univ_two]
end ModelOperatorWeights
end MonopoleEquations
