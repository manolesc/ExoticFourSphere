import MonopoleEquations.WeightedAnalysis.CoshWeightEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace GaugeFixingIndex
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem sqrt_coshWeight_mul_connectionWeight_div [Fact WeightProperties] [Fact ScaleFunctionsProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) :
    √(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ) * (connectionWeight z / D.weightedPairingRatio s z) = slowWeight z ^ 2 * (coshWeight z / (D.warpedMetricAt s).fiberWarpProduct z) := by
  obtain ⟨-, -, -, -, -, hz6, hDp⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, hτ, -⟩ := hDp D hD
  have hl1 : 0 < doubledLengthScale z := (hz6 z).2.2.2.1
  have hrho : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
  have hW1 : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hW : 0 < (D.warpedMetricAt s).fiberWarpProduct z := (coshWeight_le_nine_mul_fiberWarpProduct (D.path.tauAt s) (hτ s).1 z).2
  have hq : 0 < doubledLengthScale z ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hl1 _
  have e2 : doubledLengthScale z ^ (2 / 10 : ℝ) = doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hl1]; norm_num
  have hs : 0 < √(coshWeight z) := Real.sqrt_pos.2 hW1
  have hss : √(coshWeight z) * √(coshWeight z) = coshWeight z := Real.mul_self_sqrt hW1.le
  unfold connectionWeight CouplingPath.weightedPairingRatio CouplingPath.pairingRatio
  rw [e2]
  generalize doubledLengthScale z ^ (1 / 10 : ℝ) = q at hq ⊢
  generalize √(coshWeight z) = w at hs hss ⊢
  rw [← hss]
  have : 0 < slowWeight z := by linarith
  field_simp

theorem rapid_weighted_couplingScale [Fact WeightProperties] [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
    (f : ℂ → GaugeAlgebra) (hf : IsRapidlyDecaying f) :
    IsRapidlyDecaying (fun z => (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ((connectionWeight z / D.weightedPairingRatio s z) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (f z))) := by
  obtain ⟨hl1, hW1w, hωA, -, -, hz6, hDp⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, hτ, -, -, -, -, -, -, -, -, hN, -⟩ := hDp D hD
  obtain ⟨-, hmul, hpow, hinv, htame, -, -, -, -, -, -, -, -, hF, -⟩ := (Fact.out : WeightClassProperties)
  set g : ℂ → ℝ := fun z => (coshWeight z ^ (1 / 2 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ)) * (connectionWeight z * (D.weightedPairingRatio s z)⁻¹) with hg
  have hgw : IsWeight g := hmul _ _ (hmul _ _ (hpow _ _ hW1w) (hpow _ _ hl1)) (hmul _ _ hωA (hinv _ (hF _ hN s)))
  have hg' : ∀ z, g z = √(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ) * (connectionWeight z / D.weightedPairingRatio s z) := by
    intro z; simp only [hg, Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hgb : ∀ z ∈ originComplement, g z ≤ 9 * slowWeight z ^ (2 : ℝ) := by
    intro z _
    rw [hg', sqrt_coshWeight_mul_connectionWeight_div D hD s z, Real.rpow_two]
    have hW1 : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
    have hW : coshWeight z ≤ 9 * (D.warpedMetricAt s).fiberWarpProduct z ∧ 0 < (D.warpedMetricAt s).fiberWarpProduct z := coshWeight_le_nine_mul_fiberWarpProduct (D.path.tauAt s) (hτ s).1 z
    have : coshWeight z / (D.warpedMetricAt s).fiberWarpProduct z ≤ 9 := by
      rw [div_le_iff₀ hW.2]; exact hW.1
    nlinarith [sq_nonneg (slowWeight z)]
  have hgt : IsScaledDerivBounded 2 g := htame g 2 9 hgw hgb
  intro p
  have T1 := (Fact.out : ScaledDerivBoundedCalculus) ℝ GaugeAlgebra GaugeAlgebra
  have T2 := (Fact.out : ScaledDerivBoundedCalculus) GaugeAlgebra GaugeAlgebra GaugeAlgebra
  have h1 : IsScaledDerivBounded (p - 2) fun z => InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (f z) := T2.2.2.2.2.1 (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling) (p - 2) f (hf (p - 2))
  have h2 := T1.2.2.2.2.2.1 (ContinuousLinearMap.lsmul ℝ ℝ) 2 (p - 2) g _ hgt h1
  rw [show (2 : ℝ) + (p - 2) = p by ring] at h2
  refine T2.2.2.1 p _ _ h2 fun z _ => ?_
  simp only [ContinuousLinearMap.lsmul_apply, smul_smul, hg']
end GaugeFixingIndex
end MonopoleEquations
