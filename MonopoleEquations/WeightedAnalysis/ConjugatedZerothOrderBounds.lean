import MonopoleEquations.WeightedAnalysis.WeightRatioLogDerivatives
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelOperatorWeights

theorem isScaledDerivBoundedFamily_triple [Fact ScaledDerivBoundedCalculus] {p : ℝ} {X1 X2 X3 : ℝ → ℂ → ℝ} (h1 : IsScaledDerivBoundedFamily p X1) (h2 : IsScaledDerivBoundedFamily p X2)
    (h3 : IsScaledDerivBoundedFamily p X3) : IsScaledDerivBoundedFamily p (fun s z => (X1 s z, X2 s z, X3 s z)) := by
  have h := isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_clm_comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) h1)
    (isScaledDerivBoundedFamily_clm_comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) ∘L (ContinuousLinearMap.inl ℝ ℝ ℝ)) h2))
    (isScaledDerivBoundedFamily_clm_comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) ∘L (ContinuousLinearMap.inr ℝ ℝ ℝ)) h3)
  exact isScaledDerivBoundedFamily_congr h fun s z _ => by simp

theorem remainderPart_eq_sum_symbol_comp_fieldDiagonal [Fact FieldComponentProperties] (D : CouplingPath) (s : ℝ) (z : ℂ) : D.remainderPart s z =
    ∑ j, symbol j ∘L fieldDiagonal (lengthScale z * partialLogDeriv (baseConnectionWeightRatio D s) z j) (lengthScale z * partialLogDeriv (fiberConnectionWeightRatio D s) z j) (lengthScale z * partialLogDeriv (spinorWeightRatio D s) z j) := by
  simp only [CouplingPath.remainderPart]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fieldDiagonal_mul_left, ContinuousLinearMap.comp_smul]
  rfl

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] [Fact WeightProperties] [Fact ScaledJetCalculus] {D : CouplingPath} (hD : D.IsAdmissible)
include hD
theorem isScaledDerivBoundedFamily_lengthScale_mul_partialLogDeriv {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {f : ℝ → ℂ → ℝ} (j : Fin 2)
    (hf : ∀ s, ∀ z ∈ originComplement, lengthScale z * partialLogDeriv (f s) z j = -(3 / 2) * scaledLogDerivSlowWeight z (coordDirection j) + a s * scaledLogDerivScaleRatio z (coordDirection j) + 1 / 2 * scaledDerivLogCoefficientRatio D s z (coordDirection j)) :
    IsScaledDerivBoundedFamily (-1) (fun s z => lengthScale z * partialLogDeriv (f s) z j) := by
  have A1 : IsScaledDerivBoundedFamily (-1) (fun (_ : ℝ) z => -(3 / 2) * scaledLogDerivSlowWeight z (coordDirection j)) :=
    isScaledDerivBoundedFamily_const (isScaledDerivBounded_congr ((isScaledDerivBounded_scaledLogDerivSlowWeight (coordDirection j)).smul (-(3 / 2))) fun z _ => by simp)
  have A2 : IsScaledDerivBoundedFamily (-1) (fun s z => a s * scaledLogDerivScaleRatio z (coordDirection j)) :=
    isScaledDerivBoundedFamily_mul (a := fun s _ => a s) (isScaledDerivBoundedFamily_zero_of_contDiff ha) (isScaledDerivBoundedFamily_const (isRapidlyDecaying_scaledLogDerivScaleRatio (coordDirection j) (-1)))
  have A3 : IsScaledDerivBoundedFamily (-1) (fun s z => 1 / 2 * scaledDerivLogCoefficientRatio D s z (coordDirection j)) :=
    isScaledDerivBoundedFamily_mul (a := fun _ _ => (1 / 2 : ℝ)) (isScaledDerivBoundedFamily_zero_of_contDiff (a := fun _ => (1 / 2 : ℝ)) contDiff_const) (isScaledDerivBoundedFamily_scaledDerivLogCoefficientRatio hD (coordDirection j) (-1))
  exact isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add A1 A2) A3) fun s z hz => (hf s z hz).symm

theorem isScaledDerivBoundedFamily_remainderPart [Fact FieldComponentProperties] : IsScaledDerivBoundedFamily (-1) D.remainderPart := by
  obtain ⟨Ldiag, hLdiag⟩ := exists_continuousLinearMap_eq_fieldDiagonal
  have hj : ∀ j : Fin 2, IsScaledDerivBoundedFamily (-1) (fun s z => symbol j ∘L fieldDiagonal (lengthScale z * partialLogDeriv (baseConnectionWeightRatio D s) z j) (lengthScale z * partialLogDeriv (fiberConnectionWeightRatio D s) z j)
      (lengthScale z * partialLogDeriv (spinorWeightRatio D s) z j)) := fun j =>
    isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_clm_comp ((ContinuousLinearMap.compL ℝ FieldSpace FieldSpace DeformationTarget (symbol j)) ∘L Ldiag) (isScaledDerivBoundedFamily_triple
      (isScaledDerivBoundedFamily_lengthScale_mul_partialLogDeriv hD (a := fun _ => 1 / 2) contDiff_const j fun s z hz => (lengthScale_mul_partialLogDeriv_weightRatios hD s hz j).1)
      (isScaledDerivBoundedFamily_lengthScale_mul_partialLogDeriv hD (a := fun s => D.coneExponentAt s - 1 / 2) ((contDiff_coneExponentAt hD).sub contDiff_const) j fun s z hz => (lengthScale_mul_partialLogDeriv_weightRatios hD s hz j).2.1)
      (isScaledDerivBoundedFamily_lengthScale_mul_partialLogDeriv hD (a := fun s => D.coneExponentAt s / 2) ((contDiff_coneExponentAt hD).div_const 2) j fun s z hz => (lengthScale_mul_partialLogDeriv_weightRatios hD s hz j).2.2)))
      fun s z _ => by simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.compL_apply, hLdiag]
  exact isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_add (hj 0) (hj 1)) fun s z _ => by rw [remainderPart_eq_sum_symbol_comp_fieldDiagonal, Fin.sum_univ_two]

theorem isScaledDerivBoundedFamily_modelCoefficient [Fact FieldComponentProperties] [Fact SeedReferenceProperties] : IsScaledDerivBoundedFamily 0 D.modelCoefficient :=
  isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_symmetricModelPart hD) (isScaledDerivBoundedFamily_fiberDirectionPart hD)) (isScaledDerivBoundedFamily_mono (by norm_num) (isScaledDerivBoundedFamily_remainderPart hD)))
    fun s z _ => rfl

theorem isWeightFamily_pairingRatio : IsWeightFamily D.pairingRatio := ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem isScaledDerivBounded_conjugatedZerothOrderPart [Fact FieldComponentProperties] [Fact SeedReferenceProperties] (s : ℝ) : IsScaledDerivBounded 0 (D.conjugatedZerothOrderPart s) := by
  obtain ⟨Ldiag, hLdiag⟩ := exists_continuousLinearMap_eq_fieldDiagonal
  have hN := isWeight_of_isWeightFamily (isWeightFamily_weightedPairingRatio hD) s
  have hN' := isWeight_of_isWeightFamily (isWeightFamily_pairingRatio hD) s
  have hj : ∀ j : Fin 2, IsScaledDerivBounded 0 (fun z => symbol j ∘L fieldDiagonal (lengthScale z * partialLogDeriv (D.weightedPairingRatio s) z j) (lengthScale z * partialLogDeriv (D.pairingRatio s) z j)
      (lengthScale z * partialLogDeriv (D.pairingRatio s) z j)) := fun j =>
    isScaledDerivBounded_congr (isScaledDerivBounded_clm_comp ((ContinuousLinearMap.compL ℝ FieldSpace FieldSpace DeformationTarget (symbol j)) ∘L Ldiag)
      (isScaledDerivBounded_prodMk (isScaledDerivBounded_lengthScale_mul_partialLogDeriv hN j) (isScaledDerivBounded_prodMk (isScaledDerivBounded_lengthScale_mul_partialLogDeriv hN' j) (isScaledDerivBounded_lengthScale_mul_partialLogDeriv hN' j))))
      fun z _ => by simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.compL_apply, hLdiag]
  have h := (isScaledDerivBounded_of_isScaledDerivBoundedFamily (isScaledDerivBoundedFamily_modelCoefficient hD) s).add (((hj 0).add (hj 1)).smul (-1))
  refine isScaledDerivBounded_congr h fun z _ => ?_
  simp only [CouplingPath.conjugatedZerothOrderPart, Pi.add_apply, Pi.smul_apply, Fin.sum_univ_two, Finset.smul_sum]
  rw [fieldDiagonal_mul_left, fieldDiagonal_mul_left, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul]
  simp only [neg_smul, one_smul, smul_add]
  abel
end
end ModelOperatorWeights
end MonopoleEquations
