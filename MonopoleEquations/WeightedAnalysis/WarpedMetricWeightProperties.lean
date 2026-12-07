import MonopoleEquations.WeightedAnalysis.WarpedWeightFamilies
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricWeights
open WeightedPuncturedPlane ModelDeformationComplex
open PlanarFieldEquations hiding radialCutoff puncturedPlane

section
variable [Fact ScaleFunctionsProperties] (D : CouplingPath) (s : ℝ) (z : ℂ)

theorem logConformalFactor_neg : (D.warpedMetricAt s).logConformalFactor (-z) = (D.warpedMetricAt s).logConformalFactor z := by
  have hc : PlanarFieldEquations.radialCutoff (-z) = PlanarFieldEquations.radialCutoff z := cutoff_neg z
  show (coneExponent (D.path.tauAt s) - 1) * PlanarFieldEquations.radialCutoff (-z) * Real.log ‖-z‖ = (coneExponent (D.path.tauAt s) - 1) * PlanarFieldEquations.radialCutoff z * Real.log ‖z‖
  rw [hc, norm_neg]

theorem firstFiberWarp_neg : (D.warpedMetricAt s).firstFiberWarp (-z) = (D.warpedMetricAt s).firstFiberWarp z := by
  have hc : PlanarFieldEquations.radialCutoff (-z) = PlanarFieldEquations.radialCutoff z := cutoff_neg z
  show 1 + (1 - (1 - D.path.tauAt s) * PlanarFieldEquations.radialCutoff (-z)) * (Real.cosh (-z).re - 1) =
    1 + (1 - (1 - D.path.tauAt s) * PlanarFieldEquations.radialCutoff z) * (Real.cosh z.re - 1)
  rw [hc, Complex.neg_re, Real.cosh_neg]

theorem secondFiberWarp_neg : (D.warpedMetricAt s).secondFiberWarp (-z) = (D.warpedMetricAt s).secondFiberWarp z := by
  have hc : PlanarFieldEquations.radialCutoff (-z) = PlanarFieldEquations.radialCutoff z := cutoff_neg z
  show 1 + (1 - (1 - D.path.tauAt s) * PlanarFieldEquations.radialCutoff (-z)) * (Real.cosh (-z).im - 1) =
    1 + (1 - (1 - D.path.tauAt s) * PlanarFieldEquations.radialCutoff z) * (Real.cosh z.im - 1)
  rw [hc, Complex.neg_im, Real.cosh_neg]

theorem fiberWarpProduct_neg : (D.warpedMetricAt s).fiberWarpProduct (-z) = (D.warpedMetricAt s).fiberWarpProduct z := by
  show (D.warpedMetricAt s).firstFiberWarp (-z) * (D.warpedMetricAt s).secondFiberWarp (-z) = (D.warpedMetricAt s).firstFiberWarp z * (D.warpedMetricAt s).secondFiberWarp z
  rw [firstFiberWarp_neg, secondFiberWarp_neg]

theorem commonWeight_neg : D.commonWeight s (-z) = D.commonWeight s z := by unfold CouplingPath.commonWeight; rw [slowWeight_neg, lengthScale_neg, coshWeight_neg]

theorem commonDualWeight_neg : D.commonDualWeight s (-z) = D.commonDualWeight s z := by unfold CouplingPath.commonDualWeight; rw [slowWeight_neg, lengthScale_neg, coshWeight_neg]

theorem pairingRatio_neg : D.pairingRatio s (-z) = D.pairingRatio s z := by unfold CouplingPath.pairingRatio; rw [slowWeight_neg, fiberWarpProduct_neg, coshWeight_neg]

theorem log_lengthScale_eq_cutoff_mul_log_norm : Real.log (lengthScale z) = diskCutoff z * Real.log ‖z‖ := by unfold lengthScale; exact Real.log_exp _

theorem exp_logConformalFactor_eq_lengthScale_rpow : Real.exp ((D.warpedMetricAt s).logConformalFactor z) = lengthScale z ^ (D.coneExponentAt s - 1) := by
  rw [Real.rpow_def_of_pos (lengthScale_pos z), log_lengthScale_eq_cutoff_mul_log_norm]
  show Real.exp ((coneExponent (D.path.tauAt s) - 1) * WeightedPuncturedPlane.diskCutoff z * Real.log ‖z‖) =
    Real.exp (WeightedPuncturedPlane.diskCutoff z * Real.log ‖z‖ * (coneExponent (D.path.tauAt s) - 1))
  ring_nf

theorem normalizations_referenceConfiguration_eq_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) (s s' : ℝ) : D.fieldNormalization s z = D.fieldNormalization s' z ∧ D.equationNormalization s z = D.equationNormalization s' z ∧
    D.gaugeNormalization s z = D.gaugeNormalization s' z ∧ D.referenceConfigurationAt s z = D.referenceConfigurationAt s' z := by
  have he := lengthScale_eq_one_of_one_le_norm h
  have hl : doubledLengthScale z = 1 := doubledLengthScale_eq_one_of_le_norm (by linarith)
  have hc : PlanarFieldEquations.radialCutoff z = 0 := (cutoff_mem_unitInterval_and_eq_one_or_zero z).2.2.2 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [CouplingPath.fieldNormalization, CouplingPath.baseConnectionWeight, CouplingPath.fiberConnectionWeight, CouplingPath.spinorWeight, CouplingPath.commonWeight, he, hl, Real.one_rpow]
  · simp only [CouplingPath.equationNormalization, CouplingPath.baseConnectionDualWeight, CouplingPath.fiberConnectionDualWeight, CouplingPath.spinorDualWeight, CouplingPath.commonDualWeight, he, hl, Real.one_rpow]
  · simp only [CouplingPath.gaugeNormalization, CouplingPath.baseConnectionDualWeight, CouplingPath.commonDualWeight, he, hl, Real.one_rpow]
  · simp [CouplingPath.referenceConfigurationAt, referenceConfiguration, hc]

theorem weights_and_warps_neg : D.baseConnectionWeight s (-z) = D.baseConnectionWeight s z ∧ D.fiberConnectionWeight s (-z) = D.fiberConnectionWeight s z ∧ D.spinorWeight s (-z) = D.spinorWeight s z ∧
    D.baseConnectionDualWeight s (-z) = D.baseConnectionDualWeight s z ∧ D.fiberConnectionDualWeight s (-z) = D.fiberConnectionDualWeight s z ∧ D.spinorDualWeight s (-z) = D.spinorDualWeight s z ∧ D.weightedPairingRatio s (-z) = D.weightedPairingRatio s z ∧
    D.pairingRatio s (-z) = D.pairingRatio s z ∧ (D.warpedMetricAt s).logConformalFactor (-z) = (D.warpedMetricAt s).logConformalFactor z ∧ (D.warpedMetricAt s).firstFiberWarp (-z) = (D.warpedMetricAt s).firstFiberWarp z ∧
    (D.warpedMetricAt s).secondFiberWarp (-z) = (D.warpedMetricAt s).secondFiberWarp z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, pairingRatio_neg D s z, logConformalFactor_neg D s z, firstFiberWarp_neg D s z, secondFiberWarp_neg D s z⟩
  · unfold CouplingPath.baseConnectionWeight; rw [commonWeight_neg, doubledLengthScale_neg]
  · unfold CouplingPath.fiberConnectionWeight; rw [commonWeight_neg, doubledLengthScale_neg]
  · unfold CouplingPath.spinorWeight; rw [commonWeight_neg, doubledLengthScale_neg]
  · unfold CouplingPath.baseConnectionDualWeight; rw [commonDualWeight_neg, doubledLengthScale_neg]
  · unfold CouplingPath.fiberConnectionDualWeight; rw [commonDualWeight_neg, doubledLengthScale_neg]
  · unfold CouplingPath.spinorDualWeight; rw [commonDualWeight_neg, doubledLengthScale_neg]
  · unfold CouplingPath.weightedPairingRatio; rw [pairingRatio_neg, doubledLengthScale_neg]
end

end WarpedMetricWeights

open WarpedMetricWeights WeightedPuncturedPlane ModelDeformationComplex
open PlanarFieldEquations hiding radialCutoff puncturedPlane

theorem weightProperties_of_calculus [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] : WeightProperties := by
  refine ⟨isWeight_doubledLengthScale, isWeight_coshWeight, isWeight_connectionWeight, isScaledDerivBounded_zero_connectionWeight, isWeight_modelWeight, fun z => ⟨doubledLengthScale_neg z, coshWeight_neg z, connectionWeight_neg z, doubledLengthScale_pos z,
    doubledLengthScale_le_one z, fun h => doubledLengthScale_eq_one_of_le_norm h, fun h0 h => doubledLengthScale_eq_two_mul_norm h0 h, fun a => modelWeight_neg a z⟩, fun D hD => ?_⟩
  refine ⟨contDiff_coneExponentAt D, contDiff_tauAt D.path, contDiff_exponentsAt D.path,
    fun s => ⟨tauAt_mem_Icc hD s, (two_thirds_le_coneExponentAt_and_le_one hD s).1, (two_thirds_le_coneExponentAt_and_le_one hD s).2⟩, couplings_pos_and_sqrtTwiceCoupling_identities hD, exp_logConformalFactor_eq_lengthScale_rpow D,
    isWeightFamily_baseConnectionWeight D, isWeightFamily_fiberConnectionWeight D, isWeightFamily_spinorWeight D, isWeightFamily_baseConnectionDualWeight D, isWeightFamily_fiberConnectionDualWeight D, isWeightFamily_spinorDualWeight D, isWeightFamily_weightedPairingRatio hD, isWeightFamily_pairingRatio hD,
    isWeightFamily_baseConnectionWeight_inv D, isWeightFamily_fiberConnectionWeight_inv D, isWeightFamily_spinorWeight_inv D, isWeightFamily_firstFiberWarp_warpedMetricAt hD, isWeightFamily_secondFiberWarp_warpedMetricAt hD, isWeightFamily_fiberWarpProduct hD, isScaledDerivBounded_weightedPairingRatio_and_pairingRatio hD,
    fun s z => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := weights_and_warps_neg D s z
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun h s' => normalizations_referenceConfiguration_eq_of_one_le_norm D h s s'⟩

instance instFactWeightProperties [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] :
    Fact WeightProperties := ⟨weightProperties_of_calculus⟩

end MonopoleEquations
