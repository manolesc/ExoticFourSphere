import MonopoleEquations.WeightedAnalysis.BlendedCoefficientMap
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace OuterWeightedDecay
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane

variable [Fact ScaleFunctionsProperties]

theorem contDiff_outerSqrtCoshWeight : ContDiff ℝ ∞ outerSqrtCoshWeight := contDiff_sqrt_coshWeight.mul (contDiff_const.sub contDiff_cutoff)
theorem outerSqrtCoshWeight_neg (z : ℂ) : outerSqrtCoshWeight (-z) = outerSqrtCoshWeight z := by simp only [outerSqrtCoshWeight, coshWeight_neg, cutoff_neg]
theorem outerSqrtCoshWeight_eq_zero_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : outerSqrtCoshWeight z = 0 := by simp [outerSqrtCoshWeight, cutoff_eq_one_of_norm_le_half h]
theorem outerSqrtCoshWeight_eq_sqrt_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : outerSqrtCoshWeight z = √(coshWeight z) := by simp [outerSqrtCoshWeight, cutoff_eq_zero_of_one_le_norm h]

theorem contDiffOn_outerWeightedSubOne {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g originComplement) : ContDiffOn ℝ ∞ (outerWeightedSubOne g) originComplement :=
  contDiff_outerSqrtCoshWeight.contDiffOn.smul (toAmbientSpace.contDiff.comp_contDiffOn (hg.sub contDiffOn_const))

theorem outerWeightedSubOne_eq_conjImaginaryUnit_neg [Fact FrameChangeActionProperties] {g : ℂ → GaugeAmbientAlgebra 2 2} (hn : ∀ z ∈ originComplement, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)) :
    ∀ z ∈ originComplement, outerWeightedSubOne g z = conjImaginaryUnit (outerWeightedSubOne g (-z)) := by
  intro z hz
  have hu : imaginaryUnitGauge * star imaginaryUnitGauge = 1 := Unitary.mul_star_self_of_mem (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.1
  have h1 : imaginaryUnitGauge * (g (-z) - 1) * star imaginaryUnitGauge = g z - 1 := by
    rw [mul_sub, sub_mul, mul_one, hu, ← hn z hz, mul_assoc, hu, mul_one]
  show outerSqrtCoshWeight z • toAmbientSpace (g z - 1) =
    toAmbientSpace ((ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra 2 2) imaginaryUnitGauge (star imaginaryUnitGauge)) (ofAmbientSpace (outerSqrtCoshWeight (-z) • toAmbientSpace (g (-z) - 1))))
  rw [map_smul, ofAmbientSpace_toAmbientSpace, map_smul, map_smul, ContinuousLinearMap.mulLeftRight_apply, h1, outerSqrtCoshWeight_neg]

theorem outerWeightedSubOne_eventuallyEq_zero_of_norm_lt {g : ℂ → GaugeAmbientAlgebra 2 2} {z : ℂ} (h : ‖z‖ < 1 / 2) : outerWeightedSubOne g =ᶠ[𝓝 z] 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
  have hw' : ‖w‖ < 1 / 2 := hw
  simp [outerWeightedSubOne, outerSqrtCoshWeight_eq_zero_of_norm_le hw'.le]

theorem outerWeightedSubOne_eventuallyEq_of_one_lt_norm {g : ℂ → GaugeAmbientAlgebra 2 2} {z : ℂ} (h : 1 < ‖z‖) : outerWeightedSubOne g =ᶠ[𝓝 z] fun w => √(coshWeight w) • toAmbientSpace (g w - 1) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
  have hw' : 1 < ‖w‖ := hw
  simp [outerWeightedSubOne, outerSqrtCoshWeight_eq_sqrt_of_one_le_norm hw'.le]

theorem integrable_weightedNormIntegrand_outerWeightedSubOne {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g originComplement) {C : ℝ} (hF : WeightedL2BoundAwayFromOrigin 0 0 C fun z => g z - 1) :
    Integrable (weightedNormIntegrand 0 0 (outerWeightedSubOne g)) := by
  have hw : ∀ z, weightedNormIntegrand 0 0 (outerWeightedSubOne g) z = ‖outerWeightedSubOne g z‖ ^ 2 / lengthScale z ^ 2 := by
    intro z; simp [weightedNormIntegrand, scaledJetNormSq, norm_iteratedFDeriv_zero]
  set S : Set ℂ := {z | 1 / 2 ≤ ‖z‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  set G : ℂ → ℝ := fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm 0 (fun z => g z - 1) z ^ 2
  have hG : ∀ z, G z = coshWeight z * ‖g z - 1‖ ^ 2 := by
    intro z; simp [G, iteratedFDerivNorm, norm_iteratedFDeriv_zero]
  have hint : Integrable (fun z => (4 * ‖toAmbientSpace‖ ^ 2) * S.indicator G z) :=
    (hF.1.integrable_indicator hS).const_mul _
  refine hint.mono' ?_ (Eventually.of_forall fun z => ?_)
  · have hc : ContinuousOn (fun z => ‖outerWeightedSubOne g z‖ ^ 2 / lengthScale z ^ 2) originComplement :=
      ((contDiffOn_outerWeightedSubOne hg).continuousOn.norm.pow 2).div (isWeight_lengthScale.contDiffOn.continuousOn.pow 2)
        (fun z _ => pow_ne_zero 2 (lengthScale_pos z).ne')
    have := hc.aestronglyMeasurable (μ := volume) isOpen_puncturedPlane.measurableSet
    rw [show originComplement = ({0} : Set ℂ)ᶜ from rfl, restrict_compl_singleton] at this
    exact this.congr (Eventually.of_forall fun z => (hw z).symm)
  · have hb0 : 0 ≤ (4 * ‖toAmbientSpace‖ ^ 2) * S.indicator G z := by
      refine mul_nonneg (by positivity) (Set.indicator_nonneg (fun z _ => ?_) z)
      rw [hG]; exact mul_nonneg (coshWeight_pos z).le (sq_nonneg _)
    rw [hw, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hz : ‖z‖ < 1 / 2
    · rw [(outerWeightedSubOne_eventuallyEq_zero_of_norm_lt hz).eq_of_nhds]; simpa using hb0
    · have hzS : z ∈ S := le_of_not_gt hz
      have hz0 : z ∈ originComplement := fun h => by
        have : z = 0 := h
        rw [this, norm_zero] at hz; norm_num at hz
      rw [Set.indicator_of_mem hzS, hG]
      have hl : 1 / 2 ≤ lengthScale z := le_trans (le_min (le_of_not_gt hz) (by norm_num)) (min_norm_one_le_lengthScale hz0)
      have hl2 : 1 / 4 ≤ lengthScale z ^ 2 := by nlinarith
      have hcw : |outerSqrtCoshWeight z| ≤ √(coshWeight z) := by
        rw [outerSqrtCoshWeight, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have := cutoff_nonneg z; have := cutoff_le_one z
        have : |1 - diskCutoff z| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) this
      have hf : ‖outerWeightedSubOne g z‖ ≤ √(coshWeight z) * (‖toAmbientSpace‖ * ‖g z - 1‖) := by
        rw [outerWeightedSubOne, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hcw (toAmbientSpace.le_opNorm _) (norm_nonneg _) (Real.sqrt_nonneg _)
      have hf2 : ‖outerWeightedSubOne g z‖ ^ 2 ≤ coshWeight z * ‖toAmbientSpace‖ ^ 2 * ‖g z - 1‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hf 2
        rw [mul_pow, Real.sq_sqrt (coshWeight_pos z).le, mul_pow] at this; linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (outerWeightedSubOne g z), sq_nonneg ‖g z - 1‖, coshWeight_pos z]

def weightedPartialDeriv (g : ℂ → GaugeAmbientAlgebra 2 2) (i : Fin 2) (z : ℂ) : AmbientSpace := lengthScale z • fderiv ℝ (outerWeightedSubOne g) z (coordDirection i) + blendedCoeff i z • outerWeightedSubOne g z

theorem firstOrderOperator_outerWeightedSubOne_eq_sum (g : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : firstOrderOperator pairSingle blendedCoeffMap (outerWeightedSubOne g) z = ∑ i, pairSingle i (weightedPartialDeriv g i z) := by
  simp [firstOrderOperator, blendedCoeffMap, weightedPartialDeriv, Fin.sum_univ_two, smul_add]
  abel

variable [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus]
theorem isRapidlyDecaying_weightedPartialDeriv {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g originComplement)
    (hD : IsRapidlyDecaying (fun z => (√(coshWeight z) * (1 - diskCutoff z)) • fderiv ℝ g z)) (i : Fin 2) : IsRapidlyDecaying (weightedPartialDeriv g i) := by
  intro p
  have hk := isScaledDerivBounded_clm_comp (toAmbientSpace ∘L ContinuousLinearMap.apply ℝ (GaugeAmbientAlgebra 2 2) (coordDirection i)) (hD p)
  have hsm : ContDiffOn ℝ ∞ (weightedPartialDeriv g i) originComplement :=
    (isWeight_lengthScale.contDiffOn.smul (((contDiffOn_outerWeightedSubOne hg).fderiv_of_isOpen isOpen_puncturedPlane (m := ∞) (by simp)).clm_apply
      contDiffOn_const)).add ((isScaledDerivBounded_blendedCoeff i).contDiffOn.smul (contDiffOn_outerWeightedSubOne hg))
  refine isScaledDerivBounded_of_eqOn_cover (O := {z | ‖z‖ < 1 / 2}) (O' := {z | 1 < ‖z‖}) (g := 0) hsm
    (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_const continuous_norm)
    (exists_norm_lt_or_one_lt_of_lt_slowWeight (by norm_num)) ?_ ?_ (IsScaledDerivBounded.zero p) hk
  · intro z hz
    have h := outerWeightedSubOne_eventuallyEq_zero_of_norm_lt (g := g) hz
    simp [weightedPartialDeriv, h.fderiv_eq, h.eq_of_nhds]
  · intro z hz
    have hz' : 1 < ‖z‖ := hz
    have hz0 : z ∈ originComplement := fun h => by
      have : z = 0 := h
      rw [this, norm_zero] at hz'; norm_num at hz'
    have hgd : HasFDerivAt g (fderiv ℝ g z) z :=
      ((hg.differentiableOn (by simp) z hz0).differentiableAt (isOpen_puncturedPlane.mem_nhds hz0)).hasFDerivAt
    have hd := (hasFDerivAt_sqrt_coshWeight z).smul (toAmbientSpace.hasFDerivAt.comp z (hgd.sub_const 1))
    have hf := (outerWeightedSubOne_eventuallyEq_of_one_lt_norm (g := g) hz').fderiv_eq.trans hd.fderiv
    have hc := cutoff_eq_zero_of_one_le_norm hz'.le
    simp only [weightedPartialDeriv, hf, lengthScale_eq_one_of_one_le_norm hz'.le, outerWeightedSubOne, outerSqrtCoshWeight_eq_sqrt_of_one_le_norm hz'.le]
    fin_cases i <;> simp [coordDirection, blendedCoeff, tanhCoord, hc] <;> module

theorem isRapidlyDecaying_firstOrderOperator_outerWeightedSubOne {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g originComplement)
    (hD : IsRapidlyDecaying (fun z => (√(coshWeight z) * (1 - diskCutoff z)) • fderiv ℝ g z)) : IsRapidlyDecaying (firstOrderOperator pairSingle blendedCoeffMap (outerWeightedSubOne g)) := by
  intro p
  have h : ∀ i, IsScaledDerivBounded p (fun z => pairSingle i (weightedPartialDeriv g i z)) := fun i => isScaledDerivBounded_clm_comp (pairSingle i) (isRapidlyDecaying_weightedPartialDeriv hg hD i p)
  exact isScaledDerivBounded_congr ((h 0).add (h 1)) (fun z _ => by simp [firstOrderOperator_outerWeightedSubOne_eq_sum, Fin.sum_univ_two])

theorem isRapidlyDecaying_outerWeightedSubOne [Fact FrameChangeActionProperties] [Fact GradientTypeCoercive] [Fact DecayImprovement] {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g originComplement)
    (hn : ∀ z ∈ originComplement, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)) {C : ℝ} (hF : WeightedL2BoundAwayFromOrigin 0 0 C fun z => g z - 1)
    (hD : IsRapidlyDecaying (fun z => (√(coshWeight z) * (1 - diskCutoff z)) • fderiv ℝ g z)) : IsRapidlyDecaying (outerWeightedSubOne g) :=
  (Fact.out : DecayImprovement) AmbientSpace AmbientSpacePair conjImaginaryUnit pairSingle blendedCoeffMap isOrthonormalAnticommuting_and_isCoercive_blendedCoeffMap.1 isScaledDerivBounded_blendedCoeffMap isOrthonormalAnticommuting_and_isCoercive_blendedCoeffMap.2 (outerWeightedSubOne g) 0 (contDiffOn_outerWeightedSubOne hg) (outerWeightedSubOne_eq_conjImaginaryUnit_neg hn)
    (integrable_weightedNormIntegrand_outerWeightedSubOne hg hF) (isRapidlyDecaying_firstOrderOperator_outerWeightedSubOne hg hD)

end OuterWeightedDecay
end MonopoleEquations
