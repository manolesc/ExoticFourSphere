import MonopoleEquations.WeightedAnalysis.ScaledDerivBoundedCoshWeight
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeActionFreeness
variable [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact TipParallelSectionProperties]

theorem isWeight_lengthScale_mul_warp (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) :
    IsWeight (fun z => lengthScale z * (D.warpedMetricAt s).fiberWarpProduct z * Real.exp ((D.warpedMetricAt s).logConformalFactor z) * D.baseConnectionWeight s z) := by
  obtain ⟨-, -, -, -, -, -, hD'⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, -, hexp, hwa, -, -, -, -, -, -, -, -, -, -, -, -, hW, -⟩ := hD' D hD
  have hwt := (Fact.out : WeightClassProperties)
  have hell : IsWeight lengthScale := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1
  have he : IsWeight (fun z => Real.exp ((D.warpedMetricAt s).logConformalFactor z)) := by
    have := hwt.2.2.1 lengthScale (D.coneExponentAt s - 1) hell
    convert this using 2 with z
    exact hexp s z
  have hW' : IsWeight (D.warpedMetricAt s).fiberWarpProduct := hwt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hW s
  have hwa' : IsWeight (D.baseConnectionWeight s) := hwt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hwa s
  exact isWeight_mul (isWeight_mul (isWeight_mul hell hW') he) hwa'

theorem lengthScale_mul_warp_eq (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) :
    lengthScale z * (D.warpedMetricAt s).fiberWarpProduct z * Real.exp ((D.warpedMetricAt s).logConformalFactor z) * D.baseConnectionWeight s z =
      (D.warpedMetricAt s).fiberWarpProduct z * doubledLengthScale z ^ (1 / 10 : ℝ) / (slowWeight z * √(coshWeight z)) := by
  obtain ⟨-, -, -, -, -, -, hD'⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, -, hexp, -⟩ := hD' D hD
  have hE : 0 < lengthScale z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).1
  have hR : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
  have hS : 0 < √(coshWeight z) := Real.sqrt_pos.2 (coshWeight_pos z)
  have hEK : 0 < lengthScale z ^ D.coneExponentAt s := Real.rpow_pos_of_pos hE _
  rw [hexp, Real.rpow_sub_one hE.ne', CouplingPath.baseConnectionWeight, CouplingPath.commonWeight]
  field_simp

theorem fiberWarpProduct_bounds (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) :
    0 < (D.warpedMetricAt s).fiberWarpProduct z ∧ (D.warpedMetricAt s).fiberWarpProduct z ≤ coshWeight z ∧ 0 < doubledLengthScale z ^ (1 / 10 : ℝ) ∧ doubledLengthScale z ^ (1 / 10 : ℝ) ≤ 1 ∧ 1 ≤ slowWeight z := by
  obtain ⟨-, -, -, -, -, hz, hD'⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, hτ, -⟩ := hD' D hD
  obtain ⟨-, -, -, -, -, hmz, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  obtain ⟨-, -, -, -, hz2⟩ := hmz _ (hτ s).1
  obtain ⟨-, -, -, -, hP, hQ, hWW, -⟩ := hz2 z
  obtain ⟨-, -, -, hl0, hl1, -⟩ := hz z
  refine ⟨?_, hWW, Real.rpow_pos_of_pos hl0 _, Real.rpow_le_one hl0.le hl1 (by norm_num),
    ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1⟩
  show 0 < (D.warpedMetricAt s).firstFiberWarp z * (D.warpedMetricAt s).secondFiberWarp z
  exact mul_pos (lt_of_lt_of_le one_pos hP) (lt_of_lt_of_le one_pos hQ)

theorem lengthScale_mul_warp_mul_connectionWeight_le_one (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) :
    lengthScale z * (D.warpedMetricAt s).fiberWarpProduct z * Real.exp ((D.warpedMetricAt s).logConformalFactor z) * D.baseConnectionWeight s z * connectionWeight z ≤ 1 := by
  obtain ⟨hW0, hWW, hL0, hL1, hR⟩ := fiberWarpProduct_bounds D hD s z
  have hS : 0 < √(coshWeight z) := Real.sqrt_pos.2 (coshWeight_pos z)
  have hSS : √(coshWeight z) * √(coshWeight z) = coshWeight z := Real.mul_self_sqrt (coshWeight_pos z).le
  rw [lengthScale_mul_warp_eq D hD s z, connectionWeight]
  have he : (D.warpedMetricAt s).fiberWarpProduct z * doubledLengthScale z ^ (1 / 10 : ℝ) / (slowWeight z * √(coshWeight z)) * ((√(coshWeight z))⁻¹ * doubledLengthScale z ^ (1 / 10 : ℝ)) =
      (D.warpedMetricAt s).fiberWarpProduct z * doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) / (slowWeight z * (√(coshWeight z) * √(coshWeight z))) := by
    field_simp
  rw [he, hSS]
  apply div_le_one_of_le₀ _ (mul_pos (by linarith) (coshWeight_pos z)).le
  have h1 : (D.warpedMetricAt s).fiberWarpProduct z * doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) ≤ (D.warpedMetricAt s).fiberWarpProduct z := by
    have : doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) ≤ 1 := by nlinarith
    nlinarith
  nlinarith [coshWeight_pos z]

theorem lengthScale_mul_warp_mul_inv_sqrt_coshWeight_le_one (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) :
    lengthScale z * (D.warpedMetricAt s).fiberWarpProduct z * Real.exp ((D.warpedMetricAt s).logConformalFactor z) * D.baseConnectionWeight s z * (√(coshWeight z))⁻¹ ≤ 1 := by
  obtain ⟨hW0, hWW, hL0, hL1, hR⟩ := fiberWarpProduct_bounds D hD s z
  have hS : 0 < √(coshWeight z) := Real.sqrt_pos.2 (coshWeight_pos z)
  have hSS : √(coshWeight z) * √(coshWeight z) = coshWeight z := Real.mul_self_sqrt (coshWeight_pos z).le
  rw [lengthScale_mul_warp_eq D hD s z]
  have he : (D.warpedMetricAt s).fiberWarpProduct z * doubledLengthScale z ^ (1 / 10 : ℝ) / (slowWeight z * √(coshWeight z)) * (√(coshWeight z))⁻¹ =
      (D.warpedMetricAt s).fiberWarpProduct z * doubledLengthScale z ^ (1 / 10 : ℝ) / (slowWeight z * (√(coshWeight z) * √(coshWeight z))) := by
    field_simp
  rw [he, hSS]
  apply div_le_one_of_le₀ _ (mul_pos (by linarith) (coshWeight_pos z)).le
  have h1 : (D.warpedMetricAt s).fiberWarpProduct z * doubledLengthScale z ^ (1 / 10 : ℝ) ≤ (D.warpedMetricAt s).fiberWarpProduct z := by nlinarith
  nlinarith [coshWeight_pos z]

theorem isRapidlyDecaying_lengthScale_mul_couplingWeightedInner (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (ξ : D.GaugeAlgebraSectionSpace) (a : ℂ → GaugeAlgebra) (ha : IsRapidlyDecaying a) :
    IsRapidlyDecaying (fun z => lengthScale z * ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (Real.exp ((D.warpedMetricAt s).logConformalFactor z) • (D.baseConnectionWeight s z • a z)) (gaugeAlgebraFunction ξ z))) := by
  intro p
  have hk := isWeight_lengthScale_mul_warp D hD s
  have hk2 : IsScaledDerivBounded 0 (fun z => lengthScale z * (D.warpedMetricAt s).fiberWarpProduct z * Real.exp ((D.warpedMetricAt s).logConformalFactor z) * D.baseConnectionWeight s z * connectionWeight z) :=
    isScaledDerivBounded_zero_of_isWeight_of_le_one (isWeight_mul hk (Fact.out : WeightProperties).2.2.1) fun z _ => lengthScale_mul_warp_mul_connectionWeight_le_one D hD s z
  have hk3 : IsScaledDerivBounded 0 (fun z => lengthScale z * (D.warpedMetricAt s).fiberWarpProduct z * Real.exp ((D.warpedMetricAt s).logConformalFactor z) * D.baseConnectionWeight s z * (√(coshWeight z))⁻¹) :=
    isScaledDerivBounded_zero_of_isWeight_of_le_one (isWeight_mul hk isWeight_inv_sqrt_coshWeight) fun z _ => lengthScale_mul_warp_mul_inv_sqrt_coshWeight_le_one D hD s z
  have hpar : IsScaledDerivBounded 0 (D.gaugeAlgebraAngularTransport ξ.1.1) := (((Fact.out : TipParallelSectionProperties) D hD).2.2.1 ξ.1.1 ξ.1.2).2.1
  have h1 : IsScaledDerivBounded 0 (fun z => (diskCutoff z * √(coshWeight z)) • D.gaugeAlgebraAngularTransport ξ.1.1 z) := by
    simpa using isScaledDerivBounded_smul isScaledDerivBounded_cutoff_mul_sqrt_coshWeight hpar
  have h2 := isScaledDerivBounded_couplingWeightedInner D.couplings (ha p) h1
  have h3 := isScaledDerivBounded_couplingWeightedInner D.couplings (ha p) (ξ.2.2.1 0)
  have h4 := (isScaledDerivBounded_mul hk3 h2).add (isScaledDerivBounded_mul hk2 h3)
  refine isScaledDerivBounded_congr (isScaledDerivBounded_mono (by norm_num) h4) fun z _ => ?_
  have hS : √(coshWeight z) ≠ 0 := (Real.sqrt_pos.2 (coshWeight_pos z)).ne'
  simp only [Pi.add_apply, gaugeAlgebraFunction, ← couplingWeightedInnerLinear_apply, map_add, map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp

end GaugeActionFreeness
end MonopoleEquations
