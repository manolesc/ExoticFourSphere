import MonopoleEquations.WeightedAnalysis.CovariantDerivCoefficient
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations.CovariantDerivCoefficient
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem cutoff_mem_Icc_and_support [Fact ScaleFunctionsProperties] (z : ℂ) : 0 ≤ diskCutoff z ∧ diskCutoff z ≤ 1 ∧ (‖z‖ ≤ 1 / 2 → diskCutoff z = 1) ∧ (1 ≤ ‖z‖ → diskCutoff z = 0) :=
  (Fact.out : ScaleFunctionsProperties).2.1 z
theorem lengthScale_slowWeight_bounds [Fact ScaleFunctionsProperties] (z : ℂ) : 0 < lengthScale z ∧ lengthScale z ≤ 1 ∧ 1 ≤ slowWeight z ∧ diskCutoff (-z) = diskCutoff z ∧ lengthScale (-z) = lengthScale z ∧
    slowWeight (-z) = slowWeight z ∧ (1 ≤ ‖z‖ → lengthScale z = 1 ∧ ‖z‖ ≤ slowWeight z ∧ slowWeight z ≤ 1 + ‖z‖) :=
  (Fact.out : ScaleFunctionsProperties).2.2.1 z
theorem lengthScale_slowWeight_bounds_of_mem_puncturedPlane [Fact ScaleFunctionsProperties] (z : ℂ) (hz : z ∈ originComplement) : lengthScale z ≤ 2 * ‖z‖ ∧ min ‖z‖ 1 ≤ lengthScale z ∧ (‖z‖ ≤ 1 / 2 → lengthScale z = ‖z‖ ∧
    1 - Real.log ‖z‖ ≤ slowWeight z ∧ slowWeight z ≤ 2 - Real.log ‖z‖) :=
  (Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz
theorem isWeight_lengthScale [Fact ScaleFunctionsProperties] : IsWeight lengthScale := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1
theorem isWeight_slowWeight [Fact ScaleFunctionsProperties] : IsWeight slowWeight := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1
theorem contDiff_cutoff [Fact ScaleFunctionsProperties] : ContDiff ℝ ∞ diskCutoff := (Fact.out : ScaleFunctionsProperties).1
theorem exists_norm_rpow_le_mul_slowWeight_rpow [Fact ScaleFunctionsProperties] : ∀ a > (0 : ℝ), ∀ p : ℝ, ∃ C, ∀ z ∈ originComplement, ‖z‖ ≤ 1 → ‖z‖ ^ a ≤ C * slowWeight z ^ p := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-, h, -⟩ := (Fact.out : ScaleFunctionsProperties); exact h

theorem isWeight_doubledLengthScale [Fact WeightProperties] : IsWeight doubledLengthScale := (Fact.out : WeightProperties).1
theorem isWeight_connectionWeight [Fact WeightProperties] : IsWeight connectionWeight := (Fact.out : WeightProperties).2.2.1
theorem doubledLengthScale_spec [Fact WeightProperties] (z : ℂ) : doubledLengthScale (-z) = doubledLengthScale z ∧ coshWeight (-z) = coshWeight z ∧ connectionWeight (-z) = connectionWeight z ∧ 0 < doubledLengthScale z ∧ doubledLengthScale z ≤ 1 ∧
    (1 / 2 ≤ ‖z‖ → doubledLengthScale z = 1) ∧ (z ≠ 0 → ‖z‖ ≤ 1 / 4 → doubledLengthScale z = 2 * ‖z‖) := by
  obtain ⟨-,-,-,-,-, h, -⟩ := (Fact.out : WeightProperties)
  exact ⟨(h z).1, (h z).2.1, (h z).2.2.1, (h z).2.2.2.1, (h z).2.2.2.2.1, (h z).2.2.2.2.2.1, (h z).2.2.2.2.2.2.1⟩
theorem coneExponentAt_spec_of_isAdmissible [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible) : ContDiff ℝ ∞ D.coneExponentAt ∧ (∀ s, D.path.tauAt s ∈ Set.Icc (0 : ℝ) 1 ∧ 2 / 3 ≤ D.coneExponentAt s ∧ D.coneExponentAt s ≤ 1) ∧
    (∀ s z, Real.exp ((D.warpedMetricAt s).logConformalFactor z) = lengthScale z ^ (D.coneExponentAt s - 1)) := by
  obtain ⟨-,-,-,-,-,-, h⟩ := (Fact.out : WeightProperties)
  obtain ⟨h1, -, -, h4, -, h6, -⟩ := h D hD
  exact ⟨h1, h4, h6⟩
theorem weights_logConformalFactor_neg_eq [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) : D.baseConnectionWeight s (-z) = D.baseConnectionWeight s z ∧ D.fiberConnectionWeight s (-z) = D.fiberConnectionWeight s z ∧
    D.spinorWeight s (-z) = D.spinorWeight s z ∧ (D.warpedMetricAt s).logConformalFactor (-z) = (D.warpedMetricAt s).logConformalFactor z := by
  obtain ⟨-,-,-,-,-,-, h⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h22⟩ := h D hD
  obtain ⟨a1, a2, a3, -, -, -, -, -, a9, -⟩ := h22 s z
  exact ⟨a1, a2, a3, a9⟩

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
theorem connectionWeight_pos [Fact WeightProperties] (z : ℂ) : 0 < connectionWeight z := by
  unfold connectionWeight
  have := (doubledLengthScale_spec z).2.2.2.1
  have := coshWeight_pos z
  positivity

theorem inv_baseConnectionWeight_mul_connectionWeight [Fact ScaleFunctionsProperties] [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) :
    (D.baseConnectionWeight s z)⁻¹ * connectionWeight z = slowWeight z * lengthScale z ^ D.coneExponentAt s := by
  have hl := (doubledLengthScale_spec z).2.2.2.1
  have hW := coshWeight_pos z
  have he := (lengthScale_slowWeight_bounds z).1
  have hr : 0 < slowWeight z := lt_of_lt_of_le one_pos (lengthScale_slowWeight_bounds z).2.2.1
  have hk : 0 < lengthScale z ^ D.coneExponentAt s := Real.rpow_pos_of_pos he _
  have hs : 0 < √(coshWeight z) := Real.sqrt_pos.2 hW
  have hp : 0 < doubledLengthScale z ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hl _
  simp only [CouplingPath.baseConnectionWeight, CouplingPath.commonWeight, connectionWeight]
  field_simp
theorem inv_baseConnectionWeight_mul_exp_neg_mul_connectionWeight [Fact ScaleFunctionsProperties] [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) :
    (D.baseConnectionWeight s z)⁻¹ * (Real.exp (-(D.warpedMetricAt s).logConformalFactor z) * connectionWeight z) = slowWeight z * lengthScale z := by
  have he := (lengthScale_slowWeight_bounds z).1
  rw [mul_left_comm, inv_baseConnectionWeight_mul_connectionWeight hD, Real.exp_neg, (coneExponentAt_spec_of_isAdmissible hD).2.2 s z, Real.rpow_sub_one he.ne']
  have hk : 0 < lengthScale z ^ D.coneExponentAt s := Real.rpow_pos_of_pos he _
  field_simp
theorem inv_fiberConnectionWeight_mul_connectionWeight [Fact ScaleFunctionsProperties] [Fact WeightProperties] {D : CouplingPath} (s : ℝ) (z : ℂ) (h : doubledLengthScale z = 1) :
    (D.fiberConnectionWeight s z)⁻¹ * connectionWeight z = slowWeight z * lengthScale z ^ D.coneExponentAt s := by
  have hW := coshWeight_pos z
  have he := (lengthScale_slowWeight_bounds z).1
  have hr : 0 < slowWeight z := lt_of_lt_of_le one_pos (lengthScale_slowWeight_bounds z).2.2.1
  have hk : 0 < lengthScale z ^ D.coneExponentAt s := Real.rpow_pos_of_pos he _
  have hs : 0 < √(coshWeight z) := Real.sqrt_pos.2 hW
  simp only [CouplingPath.fiberConnectionWeight, CouplingPath.commonWeight, connectionWeight, h, Real.one_rpow]
  field_simp
theorem inv_spinorWeight_mul_connectionWeight [Fact ScaleFunctionsProperties] [Fact WeightProperties] {D : CouplingPath} (s : ℝ) (z : ℂ) (h : doubledLengthScale z = 1) :
    (D.spinorWeight s z)⁻¹ * connectionWeight z = slowWeight z * lengthScale z ^ D.coneExponentAt s := by
  have hW := coshWeight_pos z
  have he := (lengthScale_slowWeight_bounds z).1
  have hr : 0 < slowWeight z := lt_of_lt_of_le one_pos (lengthScale_slowWeight_bounds z).2.2.1
  have hk : 0 < lengthScale z ^ D.coneExponentAt s := Real.rpow_pos_of_pos he _
  have hs : 0 < √(coshWeight z) := Real.sqrt_pos.2 hW
  simp only [CouplingPath.spinorWeight, CouplingPath.commonWeight, connectionWeight, h, Real.one_rpow]
  field_simp

theorem referenceConfiguration_symm_and_components [Fact SeedReferenceProperties] (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) (z : ℂ) (hz : z ∈ originComplement) :
    referenceConfiguration τ y z = fieldSymmetryAction negationLift (referenceConfiguration τ y (-z)) ∧ potentialRe (warpedMetric τ) (referenceConfiguration τ y) z = (PlanarFieldEquations.radialCutoff z * z.im / ‖z‖ ^ 2) • torusVector y ∧
    potentialIm (warpedMetric τ) (referenceConfiguration τ y) z = -(PlanarFieldEquations.radialCutoff z * z.re / ‖z‖ ^ 2) • torusVector y ∧
    firstFiberPotential (referenceConfiguration τ y) z = ((1 - PlanarFieldEquations.radialCutoff z) * Real.tanh z.re / 2) • diagonalBasisSum ∧
    secondFiberPotential (referenceConfiguration τ y) z = ((1 - PlanarFieldEquations.radialCutoff z) * Real.tanh z.im / 2) • diagonalBasisSum ∧ spinorField (referenceConfiguration τ y) z = (1 - PlanarFieldEquations.radialCutoff z) • basePointSpinor := by
  obtain ⟨-,-,-,-,-, h, -⟩ := (Fact.out : SeedReferenceProperties)
  obtain ⟨-, -, h3⟩ := h τ hτ y
  obtain ⟨e1, -, e3, e4, e5, e6, e7⟩ := h3 z hz
  exact ⟨e1, e3, e4, e5, e6, e7⟩

theorem referenceConfigurationAt_neg_equivariant [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) (hz : z ∈ originComplement) :
    (D.referenceConfigurationAt s z).fst 0 = -gaugeNegationSymmetry ((D.referenceConfigurationAt s (-z)).fst 0) ∧ (D.referenceConfigurationAt s z).fst 1 = gaugeNegationSymmetry ((D.referenceConfigurationAt s (-z)).fst 1) ∧
    (D.referenceConfigurationAt s z).fst 2 = -gaugeNegationSymmetry ((D.referenceConfigurationAt s (-z)).fst 2) ∧ (D.referenceConfigurationAt s z).fst 3 = gaugeNegationSymmetry ((D.referenceConfigurationAt s (-z)).fst 3) ∧
    (D.referenceConfigurationAt s z).snd = bifundamentalDoubletFirstRep.positiveAction negationLift (D.referenceConfigurationAt s (-z)).snd := by
  have h := (referenceConfiguration_symm_and_components _ ((coneExponentAt_spec_of_isAdmissible hD).2.1 s).1 (D.path.exponentsAt s) z hz).1
  have h' : D.referenceConfigurationAt s z = fieldNegationSymmetry (D.referenceConfigurationAt s (-z)) := h
  rw [fieldNegationSymmetry_eq_mkField] at h'
  rw [h']
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
end MonopoleEquations.CovariantDerivCoefficient
