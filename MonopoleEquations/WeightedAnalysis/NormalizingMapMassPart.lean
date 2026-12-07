import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.ReferenceConfigurationWeights
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace NormalizedDeformationOperator
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem fieldSpace_ext {x y : FieldSpace} (h1 : ∀ i, x.fst i = y.fst i) (h2 : x.snd = y.snd) : x = y := by
  have e1 : x = WithLp.toLp 2 (x.fst, x.snd) := rfl
  have e2 : y = WithLp.toLp 2 (y.fst, y.snd) := rfl
  have h1' : x.fst = y.fst := PiLp.ext h1
  rw [e1, e2, h1', h2]

def normalizingMap (D : CouplingPath) (s : ℝ) (z : ℂ) : DeformationTarget →L[ℝ] DeformationTarget := deformationGaugeIncl ∘L D.gaugeNormalization s z ∘L deformationGaugeProj + deformationEquationIncl ∘L D.equationNormalization s z ∘L deformationEquationProj

theorem normalizedDeformationOperator_eq (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) : D.normalizedDeformationOperator s (D.referenceConfigurationAt s) u z =
    normalizingMap D s z (WithLp.toLp 2 (WithLp.toLp 2 (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.variation s u) z,
      (linearizedEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.variation s u) z).fst), (linearizedEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.variation s u) z).snd)) := rfl

theorem normalizingMap_fst_fst (D : CouplingPath) (s : ℝ) (z : ℂ) (w : DeformationTarget) : (normalizingMap D s z w).fst.fst = D.baseConnectionDualWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling w.fst.fst := by
  simp [normalizingMap, CouplingPath.gaugeNormalization, CouplingPath.equationNormalization, deformationGaugeIncl, deformationEquationIncl, deformationGaugeProj, deformationEquationProj, mkDeformationCLM, mkEquationCLM, equationDiagonal, equationCouplingScale, equationComponent, equationSpinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]
theorem normalizingMap_fst_snd (D : CouplingPath) (s : ℝ) (z : ℂ) (w : DeformationTarget) (k : Fin 3) : (normalizingMap D s z w).fst.snd k =
    (![D.fiberConnectionDualWeight s z, D.baseConnectionDualWeight s z, D.fiberConnectionDualWeight s z] k) • InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (w.fst.snd k) := by
  fin_cases k <;> simp [normalizingMap, CouplingPath.gaugeNormalization, CouplingPath.equationNormalization, deformationGaugeIncl, deformationEquationIncl, deformationGaugeProj, deformationEquationProj, mkDeformationCLM, mkEquationCLM, equationDiagonal, equationCouplingScale, equationComponent, equationSpinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]
theorem normalizingMap_snd (D : CouplingPath) (s : ℝ) (z : ℂ) (w : DeformationTarget) : (normalizingMap D s z w).snd = D.spinorDualWeight s z • w.snd := by
  simp [normalizingMap, CouplingPath.gaugeNormalization, CouplingPath.equationNormalization, deformationGaugeIncl, deformationEquationIncl, deformationGaugeProj, deformationEquationProj, mkDeformationCLM, mkEquationCLM, equationDiagonal, equationCouplingScale, equationComponent, equationSpinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]

theorem infinitesimalActionDual_smul_right (Φ y : MatterSpace) (a : ℝ) : bifundamentalDoubletFirstRep.infinitesimalActionDual Φ (a • y) = a • bifundamentalDoubletFirstRep.infinitesimalActionDual Φ y := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_smul_right]
theorem infinitesimalActionDual_zero_left (y : MatterSpace) : bifundamentalDoubletFirstRep.infinitesimalActionDual 0 y = 0 := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual]

theorem deformationMassPart_smul (t : GaugeFactor 2 2 → ℝ) (Φ : MatterSpace) (a : ℝ) (x : FieldSpace) : deformationMassPart t Φ (a • x) = a • deformationMassPart t Φ x := by
  apply deformationTarget_ext
  · simp [deformationMassPart, infinitesimalActionDual_smul_right]; rw [smul_comm]
  · intro k; simp [deformationMassPart, QuaternionicRepresentation.scaledMomentMap]; rw [smul_comm]
  · simp [deformationMassPart, Finset.smul_sum]
theorem deformationMassPart_zero_left (t : GaugeFactor 2 2 → ℝ) (x : FieldSpace) : deformationMassPart t 0 x = 0 := by
  apply deformationTarget_ext
  · simp [deformationMassPart, infinitesimalActionDual_zero_left]
  · intro k; simp [deformationMassPart, QuaternionicRepresentation.scaledMomentMap]
  · simp [deformationMassPart]

theorem commonDualWeight_mul_commonWeight [Fact ScaleFunctionsProperties] (D : CouplingPath) (s : ℝ) (z : ℂ) : D.commonDualWeight s z * D.commonWeight s z = slowWeight z * lengthScale z ^ D.coneExponentAt s := by
  have hr := slowWeight_pos z
  have hℓ := lengthScale_pos z
  have hW := sqrt_coshWeight_pos z
  have hk : 0 < lengthScale z ^ D.coneExponentAt s := Real.rpow_pos_of_pos hℓ _
  simp only [CouplingPath.commonDualWeight, CouplingPath.commonWeight]
  rw [show lengthScale z ^ (2 * D.coneExponentAt s) = lengthScale z ^ D.coneExponentAt s * lengthScale z ^ D.coneExponentAt s by rw [two_mul, Real.rpow_add hℓ]]
  field_simp

theorem dualWeight_mul_weight [Fact ScaleFunctionsProperties] (D : CouplingPath) (s : ℝ) (z : ℂ) : D.baseConnectionDualWeight s z * D.baseConnectionWeight s z = slowWeight z * lengthScale z ^ D.coneExponentAt s ∧
    D.fiberConnectionDualWeight s z * D.fiberConnectionWeight s z = slowWeight z * lengthScale z ^ D.coneExponentAt s ∧ D.spinorDualWeight s z * D.spinorWeight s z = slowWeight z * lengthScale z ^ D.coneExponentAt s := by
  have hl := doubledLengthScale_pos z
  refine ⟨?_, ?_, ?_⟩
  · have e : D.baseConnectionDualWeight s z * D.baseConnectionWeight s z = (D.commonDualWeight s z * D.commonWeight s z) * (doubledLengthScale z ^ (-(1/10:ℝ)) * doubledLengthScale z ^ (1/10:ℝ)) := by
      simp only [CouplingPath.baseConnectionDualWeight, CouplingPath.baseConnectionWeight]; ring
    rw [e, ← Real.rpow_add hl, show -(1/10:ℝ) + 1/10 = 0 by ring, Real.rpow_zero, mul_one, commonDualWeight_mul_commonWeight]
  · have e : D.fiberConnectionDualWeight s z * D.fiberConnectionWeight s z = (D.commonDualWeight s z * D.commonWeight s z) * (doubledLengthScale z ^ (1/10 - D.coneExponentAt s) * doubledLengthScale z ^ (D.coneExponentAt s - 1/10)) := by
      simp only [CouplingPath.fiberConnectionDualWeight, CouplingPath.fiberConnectionWeight]; ring
    rw [e, ← Real.rpow_add hl, show 1/10 - D.coneExponentAt s + (D.coneExponentAt s - 1/10) = 0 by ring, Real.rpow_zero, mul_one, commonDualWeight_mul_commonWeight]
  · have e : D.spinorDualWeight s z * D.spinorWeight s z = (D.commonDualWeight s z * D.commonWeight s z) * (doubledLengthScale z ^ (-(D.coneExponentAt s / 2)) * doubledLengthScale z ^ (D.coneExponentAt s / 2)) := by
      simp only [CouplingPath.spinorDualWeight, CouplingPath.spinorWeight]; ring
    rw [e, ← Real.rpow_add hl, show -(D.coneExponentAt s / 2) + D.coneExponentAt s / 2 = 0 by ring, Real.rpow_zero, mul_one, commonDualWeight_mul_commonWeight]

theorem weights_eq_common_of_doubledLengthScale_eq_one (D : CouplingPath) (s : ℝ) {z : ℂ} (hl : doubledLengthScale z = 1) : D.baseConnectionWeight s z = D.commonWeight s z ∧ D.fiberConnectionWeight s z = D.commonWeight s z ∧
    D.spinorWeight s z = D.commonWeight s z ∧ D.baseConnectionDualWeight s z = D.commonDualWeight s z ∧ D.fiberConnectionDualWeight s z = D.commonDualWeight s z ∧ D.spinorDualWeight s z = D.commonDualWeight s z := by
  simp [CouplingPath.baseConnectionWeight, CouplingPath.fiberConnectionWeight, CouplingPath.spinorWeight, CouplingPath.baseConnectionDualWeight, CouplingPath.fiberConnectionDualWeight, CouplingPath.spinorDualWeight, hl]

theorem normalizingMap_deformationMassPart_variation [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact ScaleFunctionsProperties] [Fact MassTermProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
    (u : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ originComplement) :
    normalizingMap D s z (deformationMassPart D.couplings (spinorField (D.referenceConfigurationAt s) z) (D.variation s u z)) = (slowWeight z * lengthScale z ^ D.coneExponentAt s * (1 - diskCutoff z)) • D.massTerm (u z) := by
  obtain ⟨-, -, -, hph⟩ := referenceConfigurationAt_components D hD s hz
  rcases doubledLengthScale_eq_one_or_cutoff_eq_one z with hl | hc
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := weights_eq_common_of_doubledLengthScale_eq_one D s hl
    have hv : D.variation s u z = D.commonWeight s z • fieldCouplingScale D.sqrtTwiceCoupling (u z) := by
      apply fieldSpace_ext
      · intro i; fin_cases i <;>
          simp [variation_fst_zero, variation_fst_one, variation_fst_two, variation_fst_three, h1, h2, fieldCouplingScale, mkFieldCLM, connectionComponent, spinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]
      · simp [variation_snd, h3, fieldCouplingScale, mkFieldCLM, connectionComponent, spinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]
    have hN : ∀ y, normalizingMap D s z y = D.commonDualWeight s z • (deformationGaugeIncl (InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (deformationGaugeProj y)) + deformationEquationIncl (equationCouplingScale D.invSqrtTwiceCoupling (deformationEquationProj y))) := by
      intro y; apply deformationTarget_ext
      · rw [normalizingMap_fst_fst, h4]; simp [deformationGaugeIncl, deformationEquationIncl, deformationGaugeProj, deformationEquationProj, mkDeformationCLM, equationCouplingScale, mkEquationCLM, equationComponent, equationSpinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]
      · intro k; rw [normalizingMap_fst_snd]; fin_cases k <;>
          simp [h4, h5, deformationGaugeIncl, deformationEquationIncl, deformationGaugeProj, deformationEquationProj, mkDeformationCLM, equationCouplingScale, mkEquationCLM, equationComponent, equationSpinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]
      · rw [normalizingMap_snd, h6]; simp [deformationGaugeIncl, deformationEquationIncl, deformationGaugeProj, deformationEquationProj, mkDeformationCLM, equationCouplingScale, mkEquationCLM, equationComponent, equationSpinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]
    obtain ⟨-, -, -, -, -, -, -, hF⟩ := (Fact.out : MassTermProperties) D hD
    rw [hv, deformationMassPart_smul, map_smul, hph, hN, hF, smul_smul, smul_smul, ← commonDualWeight_mul_commonWeight]
    congr 1; ring
  · rw [hph, hc]; simp [deformationMassPart_zero_left]

end NormalizedDeformationOperator
end MonopoleEquations
