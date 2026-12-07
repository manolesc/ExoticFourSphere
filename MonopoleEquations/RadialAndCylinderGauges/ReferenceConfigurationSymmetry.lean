import MonopoleEquations.RadialAndCylinderGauges.HyperbolicProductSeedSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace HyperbolicProductSeedField
open PlanarFieldEquations

def fieldComponentZero (ξ : GaugeAlgebra) : FieldSpace := mkField ![ξ, 0, 0, 0] 0
def fieldComponentTwo (ξ : GaugeAlgebra) : FieldSpace := mkField ![0, 0, ξ, 0] 0
def weightedAngularFieldRe (τ : ℝ) (z : ℂ) : ℝ := Real.exp (-(warpedMetric τ).logConformalFactor z) * radialCutoff z * z.im / ‖z‖ ^ 2
def weightedAngularFieldIm (τ : ℝ) (z : ℂ) : ℝ := -(Real.exp (-(warpedMetric τ).logConformalFactor z) * radialCutoff z * z.re / ‖z‖ ^ 2)

theorem referenceConfiguration_eq (τ : ℝ) (y : Fin 4 → ℝ) :
    referenceConfiguration τ y = fun z => (1 - radialCutoff z) • hyperbolicProductSeed z + weightedAngularFieldRe τ z • fieldComponentZero (torusVector y) + weightedAngularFieldIm τ z • fieldComponentTwo (torusVector y) := by
  funext z
  apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [referenceConfiguration, hyperbolicProductSeed_eq_mkField, fieldComponentZero, fieldComponentTwo, weightedAngularFieldRe, weightedAngularFieldIm, mkField]
  · simp [referenceConfiguration, hyperbolicProductSeed_eq_mkField, fieldComponentZero, fieldComponentTwo, mkField]

theorem fieldComponentZero_neg (ξ : GaugeAlgebra) : fieldComponentZero (-ξ) = -fieldComponentZero ξ := by
  apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [fieldComponentZero]
  · simp [fieldComponentZero]
theorem fieldComponentTwo_neg (ξ : GaugeAlgebra) : fieldComponentTwo (-ξ) = -fieldComponentTwo ξ := by
  apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [fieldComponentTwo]
  · simp [fieldComponentTwo]

theorem torusVector_neg_tail_eq_neg_neg_head (y : Fin 4 → ℝ) : torusVector ![y 0, y 1, -y 2, -y 3] = -torusVector ![-y 0, -y 1, y 2, y 3] := by
  simp [torusVector]; abel

section
variable [Fact InterpolatedMetricFamilyProperties]

theorem contDiff_radialCutoff_and_eq_zero_and_symm : ContDiff ℝ ∞ radialCutoff ∧ ∀ z, (1 ≤ ‖z‖ → radialCutoff z = 0) ∧ radialCutoff (-z) = radialCutoff z ∧ radialCutoff (negConj z) = radialCutoff z := by
  obtain ⟨h1, h2, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  exact ⟨h1, fun z => ⟨(h2 z).2.2.2.1, (h2 z).2.2.2.2.1, (h2 z).2.2.2.2.2⟩⟩

theorem contDiffOn_logConformalFactor_warpedMetric (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : ContDiffOn ℝ ∞ (warpedMetric τ).logConformalFactor puncturedPlane :=
  ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 τ hτ).1.contDiffOn_logConformalFactor

theorem norm_negConj (z : ℂ) : ‖negConj z‖ = ‖z‖ := by simp [negConj]

theorem logConformalFactor_warpedMetric_neg (τ : ℝ) (z : ℂ) : (warpedMetric τ).logConformalFactor (-z) = (warpedMetric τ).logConformalFactor z := by
  simp [warpedMetric, (contDiff_radialCutoff_and_eq_zero_and_symm.2 z).2.1]
theorem logConformalFactor_warpedMetric_negConj (τ : ℝ) (z : ℂ) : (warpedMetric τ).logConformalFactor (negConj z) = (warpedMetric τ).logConformalFactor z := by
  simp only [warpedMetric, (contDiff_radialCutoff_and_eq_zero_and_symm.2 z).2.2, norm_negConj]

theorem weightedAngularFieldRe_neg (τ : ℝ) (z : ℂ) : weightedAngularFieldRe τ (-z) = -weightedAngularFieldRe τ z := by
  simp [weightedAngularFieldRe, logConformalFactor_warpedMetric_neg, (contDiff_radialCutoff_and_eq_zero_and_symm.2 z).2.1, neg_div]
theorem weightedAngularFieldIm_neg (τ : ℝ) (z : ℂ) : weightedAngularFieldIm τ (-z) = -weightedAngularFieldIm τ z := by
  simp [weightedAngularFieldIm, logConformalFactor_warpedMetric_neg, (contDiff_radialCutoff_and_eq_zero_and_symm.2 z).2.1, neg_div]
theorem weightedAngularFieldRe_negConj (τ : ℝ) (z : ℂ) : weightedAngularFieldRe τ (negConj z) = weightedAngularFieldRe τ z := by
  simp only [weightedAngularFieldRe, logConformalFactor_warpedMetric_negConj, (contDiff_radialCutoff_and_eq_zero_and_symm.2 z).2.2, norm_negConj]; simp [negConj]
theorem weightedAngularFieldIm_negConj (τ : ℝ) (z : ℂ) : weightedAngularFieldIm τ (negConj z) = -weightedAngularFieldIm τ z := by
  simp only [weightedAngularFieldIm, logConformalFactor_warpedMetric_negConj, (contDiff_radialCutoff_and_eq_zero_and_symm.2 z).2.2, norm_negConj]; simp [negConj, neg_div]

theorem contDiffOn_weightedAngularFieldRe (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : ContDiffOn ℝ ∞ (weightedAngularFieldRe τ) puncturedPlane := by
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  exact ((((contDiffOn_logConformalFactor_warpedMetric τ hτ).neg.exp).mul contDiff_radialCutoff_and_eq_zero_and_symm.1.contDiffOn).mul him.contDiffOn).div
    (contDiff_norm_sq ℝ).contDiffOn fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
theorem contDiffOn_weightedAngularFieldIm (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : ContDiffOn ℝ ∞ (weightedAngularFieldIm τ) puncturedPlane := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  exact (((((contDiffOn_logConformalFactor_warpedMetric τ hτ).neg.exp).mul contDiff_radialCutoff_and_eq_zero_and_symm.1.contDiffOn).mul hre.contDiffOn).div
    (contDiff_norm_sq ℝ).contDiffOn fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)).neg

theorem contDiffOn_referenceConfiguration (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) : ContDiffOn ℝ ∞ (referenceConfiguration τ y) puncturedPlane := by
  rw [referenceConfiguration_eq]
  exact (((contDiff_const.sub contDiff_radialCutoff_and_eq_zero_and_symm.1).contDiffOn.smul contDiff_hyperbolicProductSeed.contDiffOn).add
    ((contDiffOn_weightedAngularFieldRe τ hτ).smul contDiffOn_const)).add ((contDiffOn_weightedAngularFieldIm τ hτ).smul contDiffOn_const)

theorem referenceConfiguration_of_one_le_norm (τ : ℝ) (y : Fin 4 → ℝ) (z : ℂ) (hz : 1 ≤ ‖z‖) : referenceConfiguration τ y z = hyperbolicProductSeed z := by
  rw [referenceConfiguration_eq]; simp [weightedAngularFieldRe, weightedAngularFieldIm, (contDiff_radialCutoff_and_eq_zero_and_symm.2 z).1 hz]

theorem referenceConfiguration_components (τ : ℝ) (y : Fin 4 → ℝ) (z : ℂ) (hz : z ∈ puncturedPlane) :
    potentialRe (warpedMetric τ) (referenceConfiguration τ y) z = (radialCutoff z * z.im / ‖z‖ ^ 2) • torusVector y ∧
    potentialIm (warpedMetric τ) (referenceConfiguration τ y) z = -(radialCutoff z * z.re / ‖z‖ ^ 2) • torusVector y ∧
    firstFiberPotential (referenceConfiguration τ y) z = ((1 - radialCutoff z) * Real.tanh z.re / 2) • diagonalBasisSum ∧
    secondFiberPotential (referenceConfiguration τ y) z = ((1 - radialCutoff z) * Real.tanh z.im / 2) • diagonalBasisSum ∧ spinorField (referenceConfiguration τ y) z = (1 - radialCutoff z) • basePointSpinor := by
  have hz' : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [potentialRe, referenceConfiguration_eq]
    simp [hyperbolicProductSeed_eq_mkField, fieldComponentZero, fieldComponentTwo, weightedAngularFieldRe, smul_smul]
    congr 1; rw [Real.exp_neg]; field_simp
  · simp only [potentialIm, referenceConfiguration_eq]
    simp [hyperbolicProductSeed_eq_mkField, fieldComponentZero, fieldComponentTwo, weightedAngularFieldIm, smul_smul]
    congr 1; rw [Real.exp_neg]; field_simp
  · simp [firstFiberPotential, referenceConfiguration_eq, hyperbolicProductSeed_eq_mkField, fieldComponentZero, fieldComponentTwo, smul_smul, mul_div_assoc]
  · simp [secondFiberPotential, referenceConfiguration_eq, hyperbolicProductSeed_eq_mkField, fieldComponentZero, fieldComponentTwo, smul_smul, mul_div_assoc]
  · simp [spinorField, referenceConfiguration_eq, hyperbolicProductSeed_eq_mkField, fieldComponentZero, fieldComponentTwo]
end

section
variable [Fact FrameChangeActionProperties] [Fact InterpolatedMetricFamilyProperties]

theorem fieldSymmetryAction_negationLift_fieldComponentZero (ξ : GaugeAlgebra) (h : InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ = ξ) : fieldSymmetryAction negationLift (fieldComponentZero ξ) = -fieldComponentZero ξ := by
  obtain ⟨hzK, -⟩ := negationLift_reflectionLift_spec
  rw [hzK, fieldSymmetryAction_rotationLift]
  apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [fieldComponentZero, h]
  · simp [fieldComponentZero]
theorem fieldSymmetryAction_negationLift_fieldComponentTwo (ξ : GaugeAlgebra) (h : InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ = ξ) : fieldSymmetryAction negationLift (fieldComponentTwo ξ) = -fieldComponentTwo ξ := by
  obtain ⟨hzK, -⟩ := negationLift_reflectionLift_spec
  rw [hzK, fieldSymmetryAction_rotationLift]
  apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [fieldComponentTwo, h]
  · simp [fieldComponentTwo]
theorem fieldSymmetryAction_reflectionLift_fieldComponentZero (ξ : GaugeAlgebra) : fieldSymmetryAction reflectionLift (fieldComponentZero ξ) = -fieldComponentZero (InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 ξ) := by
  rw [fieldSymmetryAction_reflectionLift]
  apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [fieldComponentZero]
  · simp [fieldComponentZero]
theorem fieldSymmetryAction_reflectionLift_fieldComponentTwo (ξ : GaugeAlgebra) : fieldSymmetryAction reflectionLift (fieldComponentTwo ξ) = fieldComponentTwo (InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 ξ) := by
  rw [fieldSymmetryAction_reflectionLift]
  apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [fieldComponentTwo]
  · simp [fieldComponentTwo]

theorem referenceConfiguration_eq_negationLift_neg (τ : ℝ) (y : Fin 4 → ℝ) (z : ℂ) : referenceConfiguration τ y z = fieldSymmetryAction negationLift (referenceConfiguration τ y (-z)) := by
  obtain ⟨-, -, -, -, hAdT, -⟩ := negationLift_reflectionLift_spec
  simp only [referenceConfiguration_eq]
  rw [map_add, map_add, map_smul, map_smul, map_smul, ← hyperbolicProductSeed_eq_negationLift_neg, fieldSymmetryAction_negationLift_fieldComponentZero _ (hAdT y), fieldSymmetryAction_negationLift_fieldComponentTwo _ (hAdT y),
    weightedAngularFieldRe_neg, weightedAngularFieldIm_neg, (contDiff_radialCutoff_and_eq_zero_and_symm.2 z).2.1]
  module

theorem referenceConfiguration_eq_reflectionLift_negConj (τ : ℝ) (y : Fin 4 → ℝ) (z : ℂ) :
    referenceConfiguration τ ![y 0, y 1, -y 2, -y 3] z = fieldSymmetryAction reflectionLift (referenceConfiguration τ y (negConj z)) := by
  obtain ⟨-, -, -, -, -, hAdTT, -⟩ := negationLift_reflectionLift_spec
  simp only [referenceConfiguration_eq]
  rw [map_add, map_add, map_smul, map_smul, map_smul, ← hyperbolicProductSeed_eq_reflectionLift_negConj, fieldSymmetryAction_reflectionLift_fieldComponentZero, fieldSymmetryAction_reflectionLift_fieldComponentTwo, hAdTT y, weightedAngularFieldRe_negConj, weightedAngularFieldIm_negConj,
    (contDiff_radialCutoff_and_eq_zero_and_symm.2 z).2.2, torusVector_neg_tail_eq_neg_neg_head, fieldComponentZero_neg, fieldComponentTwo_neg]
  module
end

end HyperbolicProductSeedField
end MonopoleEquations
