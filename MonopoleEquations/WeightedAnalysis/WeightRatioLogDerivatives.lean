import MonopoleEquations.WeightedAnalysis.LogWeightDerivatives
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelOperatorWeights

def baseConnectionWeightRatio (D : CouplingPath) (s : ℝ) : ℂ → ℝ := fun x => Real.exp ((D.warpedMetricAt s).logConformalFactor x) * D.baseConnectionWeight s x * √((D.warpedMetricAt s).fiberWarpProduct x) / modelWeight (1 / 10 - 1 / 2) x
def fiberConnectionWeightRatio (D : CouplingPath) (s : ℝ) : ℂ → ℝ := fun x => D.fiberConnectionWeight s x * √((D.warpedMetricAt s).fiberWarpProduct x) / modelWeight (1 / 2 - 1 / 10) x
def spinorWeightRatio (D : CouplingPath) (s : ℝ) : ℂ → ℝ := fun x => D.spinorWeight s x * √(Real.exp ((D.warpedMetricAt s).logConformalFactor x) * (D.warpedMetricAt s).fiberWarpProduct x) / modelWeight 0 x

section
variable [Fact ScaleFunctionsProperties] [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible)
include hD
theorem weightRatios_eq_exp_logWeight (s : ℝ) {x : ℂ} (hx : x ∈ originComplement) : baseConnectionWeightRatio D s x = Real.exp (logWeight D (1 / 2) s x) ∧
    fiberConnectionWeightRatio D s x = Real.exp (logWeight D (D.coneExponentAt s - 1 / 2) s x) ∧ spinorWeightRatio D s x = Real.exp (logWeight D (D.coneExponentAt s / 2) s x) := by
  have hP : 0 < (D.warpedMetricAt s).firstFiberWarp x := lt_of_lt_of_le one_pos (one_le_one_add_cutoff_mul_cosh_sub_one hD Complex.reCLM (s, x))
  have hQ : 0 < (D.warpedMetricAt s).secondFiberWarp x := lt_of_lt_of_le one_pos (one_le_one_add_cutoff_mul_cosh_sub_one hD Complex.imCLM (s, x))
  have h := rpow_sqrt_ratios_eq_exp (slowWeight x) (lengthScale x) (doubledLengthScale x) (coshWeight x) ((D.warpedMetricAt s).firstFiberWarp x) ((D.warpedMetricAt s).secondFiberWarp x) (baseWeight_pos x) (lengthScale_slowWeight_bounds x).1
    (weights_neg_and_doubledLengthScale_bounds x).2.2.2.1 (slowWeight_pos x) hP hQ (D.coneExponentAt s)
  simp only [baseConnectionWeightRatio, fiberConnectionWeightRatio, spinorWeightRatio, CouplingPath.baseConnectionWeight, CouplingPath.fiberConnectionWeight, CouplingPath.spinorWeight, CouplingPath.commonWeight, modelWeight, WarpedMetric.fiberWarpProduct, exp_logConformalFactor_warpedMetricAt hD]
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem lengthScale_mul_partialLogDeriv_weightRatios (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) (j : Fin 2) :
    lengthScale z * partialLogDeriv (baseConnectionWeightRatio D s) z j = -(3 / 2) * scaledLogDerivSlowWeight z (coordDirection j) + 1 / 2 * scaledLogDerivScaleRatio z (coordDirection j) + 1 / 2 * scaledDerivLogCoefficientRatio D s z (coordDirection j) ∧
    lengthScale z * partialLogDeriv (fiberConnectionWeightRatio D s) z j = -(3 / 2) * scaledLogDerivSlowWeight z (coordDirection j) + (D.coneExponentAt s - 1 / 2) * scaledLogDerivScaleRatio z (coordDirection j) + 1 / 2 * scaledDerivLogCoefficientRatio D s z (coordDirection j) ∧
    lengthScale z * partialLogDeriv (spinorWeightRatio D s) z j = -(3 / 2) * scaledLogDerivSlowWeight z (coordDirection j) + D.coneExponentAt s / 2 * scaledLogDerivScaleRatio z (coordDirection j) + 1 / 2 * scaledDerivLogCoefficientRatio D s z (coordDirection j) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [partialLogDeriv_eq_fderiv_of_eq_exp hz (fun x hx => (weightRatios_eq_exp_logWeight hD s hx).1) (lengthScale_mul_fderiv_logWeight hD _ s hz (coordDirection j)).1 j]
    exact (lengthScale_mul_fderiv_logWeight hD _ s hz (coordDirection j)).2
  · rw [partialLogDeriv_eq_fderiv_of_eq_exp hz (fun x hx => (weightRatios_eq_exp_logWeight hD s hx).2.1) (lengthScale_mul_fderiv_logWeight hD _ s hz (coordDirection j)).1 j]
    exact (lengthScale_mul_fderiv_logWeight hD _ s hz (coordDirection j)).2
  · rw [partialLogDeriv_eq_fderiv_of_eq_exp hz (fun x hx => (weightRatios_eq_exp_logWeight hD s hx).2.2) (lengthScale_mul_fderiv_logWeight hD _ s hz (coordDirection j)).1 j]
    exact (lengthScale_mul_fderiv_logWeight hD _ s hz (coordDirection j)).2
end

theorem isScaledDerivBounded_scaledLogDerivSlowWeight [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] (v : ℂ) : IsScaledDerivBounded (-1) (fun z => scaledLogDerivSlowWeight z v) := by
  have h := isScaledDerivBounded_slowWeight_rpow_smul (isScaledDerivBounded_clm_comp (ContinuousLinearMap.apply ℝ ℝ v) isScaledDerivBounded_lengthScale_smul_fderiv_slowWeight) (-1)
  rw [add_zero] at h
  refine isScaledDerivBounded_congr h fun z _ => ?_
  simp [scaledLogDerivSlowWeight, Real.rpow_neg_one]; ring

theorem isRapidlyDecaying_scaledLogDerivScaleRatio [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] (v : ℂ) : IsRapidlyDecaying (fun z => scaledLogDerivScaleRatio z v) := by
  have hd : ∀ {m : ℂ → ℝ}, IsWeight m → ContDiffOn ℝ ∞ (fun z => fderiv ℝ m z v) originComplement := fun hm =>
    contDiffOn_infty.2 fun n => (hm.contDiffOn.fderiv_of_isOpen isOpen_puncturedPlane (by exact_mod_cast le_top)).clm_apply contDiffOn_const
  refine isRapidlyDecaying_of_eq_zero_of_lt_slowWeight 4 ?_ fun z hz hr => ?_
  · exact isWeight_lengthScale.contDiffOn.mul (((isWeight_doubledLengthScale.contDiffOn.inv fun x hx => (weights_neg_and_doubledLengthScale_bounds x).2.2.2.1.ne').mul (hd isWeight_doubledLengthScale)).sub
      ((isWeight_lengthScale.contDiffOn.inv fun x hx => (lengthScale_slowWeight_bounds x).1.ne').mul (hd isWeight_lengthScale)))
  · rcases norm_lt_or_one_lt_of_four_lt_slowWeight hr with h | h
    · have e : doubledLengthScale =ᶠ[𝓝 z] fun x => 2 * lengthScale x := by
        filter_upwards [isOpen_puncturedPlane.mem_nhds hz, (isOpen_lt continuous_norm continuous_const).mem_nhds h] with x hx hx'
        rw [(weights_neg_and_doubledLengthScale_bounds x).2.2.2.2.2.2.1 hx (le_of_lt hx'), ((lengthScale_slowWeight_bounds_of_mem_puncturedPlane hx).2.2 (by linarith)).1]
      have hl := (lengthScale_slowWeight_bounds z).1.ne'
      simp only [scaledLogDerivScaleRatio]
      rw [e.fderiv_eq, fderiv_const_mul (differentiableAt_of_contDiffOn_puncturedPlane isWeight_lengthScale.contDiffOn hz), e.eq_of_nhds]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      field_simp; ring
    · have e1 : doubledLengthScale =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with x hx
        exact (weights_neg_and_doubledLengthScale_bounds x).2.2.2.2.2.1 (by linarith)
      have e2 : lengthScale =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with x hx
        exact ((lengthScale_slowWeight_bounds x).2.2.2.2.2.2 (le_of_lt hx)).1
      simp only [scaledLogDerivScaleRatio]
      rw [e1.fderiv_eq, e2.fderiv_eq]
      simp

theorem isScaledDerivBoundedFamily_scaledDerivLogCoefficientRatio [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact ScaledJetCalculus] {D : CouplingPath} (hD : D.IsAdmissible) (v : ℂ) (p : ℝ) :
    IsScaledDerivBoundedFamily p (fun s z => scaledDerivLogCoefficientRatio D s z v) := by
  have hH : ContDiff ℝ ∞ (fun q : ℝ × ℂ => fderiv ℝ (fun x => logCoefficientRatio D (q.1, x)) q.2 v) := by
    refine contDiff_infty.2 fun n => ?_
    have hf : ContDiff ℝ ∞ (Function.uncurry fun (q : ℝ × ℂ) (x : ℂ) => logCoefficientRatio D (q.1, x)) :=
      (contDiff_logCoefficientRatio hD).comp (ContDiff.prodMk (contDiff_fst.comp contDiff_fst) contDiff_snd)
    exact (ContDiff.fderiv hf contDiff_snd (by exact_mod_cast le_top)).clm_apply contDiff_const
  have hz : ∀ t z, 1 < ‖z‖ → fderiv ℝ (fun x => logCoefficientRatio D (t, x)) z v = 0 := by
    intro t z hz
    have e : (fun x => logCoefficientRatio D (t, x)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with x hx
      exact logCoefficientRatio_eq_zero_of_one_le_norm hD t (le_of_lt hx)
    rw [e.fderiv_eq]; simp
  have hK : IsScaledDerivBoundedFamily 0 (fun s z => fderiv ℝ (fun x => logCoefficientRatio D (s, x)) z v) :=
    isScaledDerivBoundedFamily_of_eq_of_one_lt_norm (H := fun q : ℝ × ℂ => fderiv ℝ (fun x => logCoefficientRatio D (q.1, x)) q.2 v) (g := fun _ => (0 : ℝ)) hH
      (isScaledDerivBounded_const _) hz
  exact isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_lengthScale_smul_of_eq_zero hK hz p) fun s z _ => by simp [scaledDerivLogCoefficientRatio]
end ModelOperatorWeights
end MonopoleEquations
