import MonopoleEquations.WeightedAnalysis.DeformationSlotMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelOperatorWeights

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact ScaledJetCalculus] {D : CouplingPath} (hD : D.IsAdmissible)
include hD

theorem isScaledDerivBoundedFamily_fiberDirectionPart : IsScaledDerivBoundedFamily 0 D.fiberDirectionPart := by
  have hl : IsScaledDerivBoundedFamily 0 (fun (_ : ℝ) z => lengthScale z / 2) :=
    isScaledDerivBoundedFamily_const (isScaledDerivBounded_congr (isScaledDerivBounded_lengthScale.smul (1 / 2)) fun z _ => by simp; ring)
  have k : ∀ (c : ℝ → ℂ → ℝ) (K : FieldSpace →L[ℝ] DeformationTarget), IsScaledDerivBoundedFamily 0 c → IsScaledDerivBoundedFamily 0 (fun s z => c s z • K) := fun c K hc =>
    isScaledDerivBoundedFamily_smul_of_zero hc (isScaledDerivBoundedFamily_const (isScaledDerivBounded_const K))
  have h := isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add
    (k _ slotMapZeroPosNegNeg (isScaledDerivBoundedFamily_mul hl (isScaledDerivBoundedFamily_derivAlongReal_logFirstFiberWarp hD))) (k _ slotMapTwoNegPosNeg (isScaledDerivBoundedFamily_mul hl (isScaledDerivBoundedFamily_derivAlongImag_logFirstFiberWarp hD))))
    (k _ slotMapZeroNegNegPos (isScaledDerivBoundedFamily_mul hl (isScaledDerivBoundedFamily_derivAlongReal_logSecondFiberWarp hD)))) (k _ slotMapTwoPosPosPos (isScaledDerivBoundedFamily_mul hl (isScaledDerivBoundedFamily_derivAlongImag_logSecondFiberWarp hD))))
    (k _ bracketSlotMapOneWithSpinorFirstUnit (isScaledDerivBoundedFamily_mul (isScaledDerivBoundedFamily_lengthScale_rpow_coneExponentAt hD) (isScaledDerivBoundedFamily_const isScaledDerivBounded_one_sub_cutoff_mul_tanh_re))))
    (k _ bracketSlotMapThreeWithSpinorThirdUnit (isScaledDerivBoundedFamily_mul (isScaledDerivBoundedFamily_lengthScale_rpow_coneExponentAt hD) (isScaledDerivBoundedFamily_const isScaledDerivBounded_one_sub_cutoff_mul_tanh_im)))
  exact isScaledDerivBoundedFamily_congr h fun s z hz => (fiberDirectionPart_eq hD s hz).symm

theorem isRapidlyDecaying_cutoff_smul_fiberDirectionPart (s : ℝ) : IsRapidlyDecaying (fun z => diskCutoff z • D.fiberDirectionPart s z) := by
  intro p
  have hk : ∀ (c : ℂ → ℝ) (K : FieldSpace →L[ℝ] DeformationTarget), IsScaledDerivBounded p c → IsScaledDerivBounded p (fun z => c z • K) := fun c K hc => by
    simpa using isScaledDerivBounded_bilinear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (FieldSpace →L[ℝ] DeformationTarget) →L[ℝ] (FieldSpace →L[ℝ] DeformationTarget)) hc
      (isScaledDerivBounded_const K)
  have hP : ∀ f : ℂ → ℝ, IsScaledDerivBounded 0 f → IsScaledDerivBounded p (fun z => diskCutoff z * (lengthScale z / 2 * f z)) := by
    intro f hf
    have h1 : IsScaledDerivBounded (p + 0) (fun z => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (lengthScale z * diskCutoff z)
        ((((1 : ℝ) / 2) • f) z)) := isScaledDerivBounded_bilinear _ (isRapidlyDecaying_lengthScale_mul_cutoff p) (hf.smul (1 / 2))
    rw [add_zero] at h1
    exact isScaledDerivBounded_congr h1 fun z _ => by simp; ring
  have hE : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ →
      IsRapidlyDecaying (fun z => diskCutoff z * (lengthScale z ^ D.coneExponentAt s * ((1 - diskCutoff z) * Real.tanh (φ z) / 2))) := by
    intro φ hφ
    refine isRapidlyDecaying_of_eq_zero_of_lt_slowWeight 4 ?_ fun z _ hr => ?_
    · have hw := (isWeight_of_isWeightFamily (isWeightFamily_lengthScale_rpow (contDiff_coneExponentAt hD)) s).contDiffOn
      have ht : ContDiff ℝ ∞ (fun z => Real.tanh (φ z)) := by
        have : (fun z => Real.tanh (φ z)) = fun z => Real.sinh (φ z) / Real.cosh (φ z) := by
          funext z; exact Real.tanh_eq_sinh_div_cosh _
        rw [this]
        exact (Real.contDiff_sinh.comp hφ).div (Real.contDiff_cosh.comp hφ) fun z => (Real.cosh_pos _).ne'
      exact contDiff_cutoff.contDiffOn.mul (hw.mul (((contDiff_const.sub contDiff_cutoff).mul ht).div_const 2).contDiffOn)
    · rcases norm_lt_or_one_lt_of_four_lt_slowWeight hr with h | h
      · simp [(cutoff_mem_unitInterval_and_support z).2.2.1 (by linarith)]
      · simp [(cutoff_mem_unitInterval_and_support z).2.2.2 (le_of_lt h)]
  have h := ((((((hk _ slotMapZeroPosNegNeg (hP _ (isScaledDerivBounded_of_isScaledDerivBoundedFamily (isScaledDerivBoundedFamily_derivAlongReal_logFirstFiberWarp hD) s))).add (hk _ slotMapTwoNegPosNeg (hP _ (isScaledDerivBounded_of_isScaledDerivBoundedFamily (isScaledDerivBoundedFamily_derivAlongImag_logFirstFiberWarp hD) s)))).add
    (hk _ slotMapZeroNegNegPos (hP _ (isScaledDerivBounded_of_isScaledDerivBoundedFamily (isScaledDerivBoundedFamily_derivAlongReal_logSecondFiberWarp hD) s)))).add (hk _ slotMapTwoPosPosPos (hP _ (isScaledDerivBounded_of_isScaledDerivBoundedFamily (isScaledDerivBoundedFamily_derivAlongImag_logSecondFiberWarp hD) s)))).add
    (hk _ bracketSlotMapOneWithSpinorFirstUnit (hE (fun z => z.re) Complex.reCLM.contDiff p))).add (hk _ bracketSlotMapThreeWithSpinorThirdUnit (hE (fun z => z.im) Complex.imCLM.contDiff p)))
  refine isScaledDerivBounded_congr h fun z hz => ?_
  simp only [Pi.add_apply, fiberDirectionPart_eq hD s hz, smul_add, smul_smul]
end
end ModelOperatorWeights
end MonopoleEquations
