import MonopoleEquations.WeightedAnalysis.RadialFluxCutoff
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialFluxEstimates
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement :=
  compl_mem_ae_iff.2 (measure_singleton 0)

theorem aestronglyMeasurable_of_continuousOn_puncturedPlane {f : ℂ → ℝ} (hf : ContinuousOn f originComplement) : AEStronglyMeasurable f volume := by
  have := hf.aestronglyMeasurable (μ := volume) isOpen_puncturedPlane.measurableSet
  rwa [show originComplement = ({0} : Set ℂ)ᶜ from rfl, MeasureTheory.restrict_compl_singleton] at this

theorem integrable_of_continuousOn_of_abs_le [Fact ScaleFunctionsProperties] {f : ℂ → ℝ} (hf : ContinuousOn f originComplement) {C : ℝ}
    (hb : ∀ z ∈ originComplement, |f z| ≤ C * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2)) : Integrable f := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hint, -⟩ := (Fact.out : ScaleFunctionsProperties)
  exact (hint.const_mul C).mono' (aestronglyMeasurable_of_continuousOn_puncturedPlane hf) (ae_mem_puncturedPlane.mono fun z hz => by
    rw [Real.norm_eq_abs]; exact hb z hz)

theorem contDiffOn_fiberWarpProduct [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : ContDiffOn ℝ ∞ (D.warpedMetricAt s).fiberWarpProduct originComplement :=
  (warpedMetricAt_isSmoothPositiveOn hD s).contDiffOn_firstFiberWarp.mul (warpedMetricAt_isSmoothPositiveOn hD s).contDiffOn_secondFiberWarp

theorem continuousOn_radialFluxDensity [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {φ : ℂ → ℝ} {ζ : ℂ → GaugeAlgebra}
    (hφs : ContDiffOn ℝ ∞ φ originComplement) (hζ : ContDiffOn ℝ ∞ ζ originComplement) : ContinuousOn (radialFluxDensity D s φ ζ) originComplement :=
  ((contDiffOn_fiberWarpProduct hD s).continuousOn.mul ((contDiffOn_fderiv_apply_self hφs isOpen_puncturedPlane).continuousOn.div
    (continuous_norm.pow 2).continuousOn fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.2 hz))).mul
    (contDiffOn_couplingWeightedInner D.couplings (contDiffOn_fderiv_apply_self hζ isOpen_puncturedPlane) hζ).continuousOn

theorem continuousOn_weightedGradientDensity [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {φ : ℂ → ℝ}
    {ζ : ℂ → GaugeAlgebra} (hφs : ContDiffOn ℝ ∞ φ originComplement) (hζ : ContDiffOn ℝ ∞ ζ originComplement) : ContinuousOn (weightedGradientDensity D s φ ζ) originComplement :=
  (hφs.continuousOn.mul (contDiffOn_fiberWarpProduct hD s).continuousOn).mul
    ((contDiffOn_couplingWeightedInner D.couplings (contDiffOn_adjointCovDerivRe_adjointCovDerivIm hD s hζ).1 (contDiffOn_adjointCovDerivRe_adjointCovDerivIm hD s hζ).1).continuousOn.add
      (contDiffOn_couplingWeightedInner D.couplings (contDiffOn_adjointCovDerivRe_adjointCovDerivIm hD s hζ).2 (contDiffOn_adjointCovDerivRe_adjointCovDerivIm hD s hζ).2).continuousOn)

theorem exists_abs_radialFluxDensity_le [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact WeightClassProperties] [Fact ScaledJetCalculus] [Fact ScaleFunctionsProperties] {D : CouplingPath} (hD : D.IsAdmissible)
    (s : ℝ) {φ : ℂ → ℝ} (hφ : IsRadialFluxCutoff φ) {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement)
    (hR : IsRapidlyDecaying (fun z => (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ζ z)) :
    ∃ C, ∀ z ∈ originComplement, |radialFluxDensity D s φ ζ z| ≤ C * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_couplingWeightedInner_le D.couplings
  obtain ⟨Cφ, hCφ⟩ := hφ.le_mul_rpow_doubledLengthScale
  obtain ⟨Cj, hCj⟩ := ((Fact.out : ScaledJetCalculus) GaugeAlgebra GaugeAlgebra GaugeAlgebra 1).2.2.2.2.2.2 fluxWeight isWeight_fluxWeight_and_inv.1
  obtain ⟨CT, hCT⟩ := (hR (-2)).scaledJetNormSq_le 1
  obtain ⟨-, -, hgeo, hgeo2, -⟩ := (Fact.out : ScaleFunctionsProperties)
  refine ⟨K * max Cφ 0 / 5 * (max Cj 0 * max CT 0), fun z hz => ?_⟩
  have hrho1 : 1 ≤ slowWeight z := (hgeo z).2.2.1
  have hr4 : 0 ≤ slowWeight z ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hC0 : 0 ≤ K * max Cφ 0 / 5 * (max Cj 0 * max CT 0) := by positivity
  by_cases h2 : 1 / 2 ≤ ‖z‖
  · have : radialFluxDensity D s φ ζ z = 0 := by unfold radialFluxDensity; rw [(hφ.eq_one_and_fderiv_eq_zero_of_le_norm z h2).2]; simp
    rw [this, abs_zero]; positivity
  push_neg at h2
  have hell : lengthScale z = ‖z‖ := ((hgeo2 z hz).2.2 h2.le).1
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hJ0 : 0 ≤ scaledJetNormSq 1 ζ z := by rw [scaledJetNormSq_one]; positivity
  have hJ : ‖fderiv ℝ ζ z z‖ * ‖ζ z‖ ≤ scaledJetNormSq 1 ζ z := by
    rw [scaledJetNormSq_one, hell]
    have h1 : ‖fderiv ℝ ζ z z‖ ≤ ‖z‖ * ‖fderiv ℝ ζ z‖ := by
      rw [mul_comm]; exact (fderiv ℝ ζ z).le_opNorm z
    have h3 : 0 ≤ ‖ζ z‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖z‖ * ‖fderiv ℝ ζ z‖ - ‖ζ z‖), mul_le_mul_of_nonneg_right h1 h3]
  have hX0 : 0 ≤ scaledJetNormSq 1 (fun w => (√(coshWeight w) * doubledLengthScale w ^ (1 / 10 : ℝ)) • ζ w) z := by
    rw [scaledJetNormSq]; positivity
  have hw : fluxWeight z ^ 2 * scaledJetNormSq 1 ζ z ≤ max Cj 0 * (max CT 0 * slowWeight z ^ (-4 : ℝ)) := by
    have a1 := (hCj ζ hζ z hz).2
    have a2 := hCT z hz
    rw [show (2 : ℝ) * -2 = -4 by norm_num] at a2
    calc fluxWeight z ^ 2 * scaledJetNormSq 1 ζ z ≤ Cj * scaledJetNormSq 1 (fun w => (√(coshWeight w) * doubledLengthScale w ^ (1 / 10 : ℝ)) • ζ w) z := a1
      _ ≤ max Cj 0 * scaledJetNormSq 1 (fun w => (√(coshWeight w) * doubledLengthScale w ^ (1 / 10 : ℝ)) • ζ w) z :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
      _ ≤ max Cj 0 * (max CT 0 * slowWeight z ^ (-4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (a2.trans ?_) (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hr4
  obtain ⟨hXφ0, hXφ, -, -⟩ := hφ.radial_fderiv_bounds z hz
  have hφb : φ z ≤ max Cφ 0 * doubledLengthScale z ^ (1 / 5 : ℝ) :=
    (hCφ z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (doubledLengthScale_pos z).le _))
  obtain ⟨-, -, hWW⟩ := one_le_fiberWarp_and_fiberWarpProduct_le_coshWeight hD s z
  have hW0 := fiberWarpProduct_pos hD s z
  have hip : |couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (ζ z)| ≤ K * scaledJetNormSq 1 ζ z :=
    (hK _ _).trans (mul_le_mul_of_nonneg_left hJ hK0)
  have hr2 : 0 < ‖z‖ ^ 2 := by positivity
  unfold radialFluxDensity
  rw [abs_mul, abs_mul, abs_of_pos hW0, abs_of_nonneg (div_nonneg hXφ0 hr2.le)]
  calc (D.warpedMetricAt s).fiberWarpProduct z * (fderiv ℝ φ z z / ‖z‖ ^ 2) * |couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (ζ z)|
      ≤ coshWeight z * (max Cφ 0 * doubledLengthScale z ^ (1 / 5 : ℝ) / 5 / ‖z‖ ^ 2) * (K * scaledJetNormSq 1 ζ z) := by
        have hl := Real.rpow_nonneg (doubledLengthScale_pos z).le (1 / 5 : ℝ)
        have hB : 0 ≤ max Cφ 0 * doubledLengthScale z ^ (1 / 5 : ℝ) / 5 / ‖z‖ ^ 2 :=
          div_nonneg (div_nonneg (mul_nonneg (le_max_right _ _) hl) (by norm_num)) hr2.le
        have hx : fderiv ℝ φ z z / ‖z‖ ^ 2 ≤ max Cφ 0 * doubledLengthScale z ^ (1 / 5 : ℝ) / 5 / ‖z‖ ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) hr2.le
        exact mul_le_mul (mul_le_mul hWW hx (div_nonneg hXφ0 hr2.le) (by linarith [one_le_coshWeight z])) hip
          (abs_nonneg _) (mul_nonneg (by linarith [one_le_coshWeight z]) hB)
    _ = K * max Cφ 0 / 5 * (fluxWeight z ^ 2 * scaledJetNormSq 1 ζ z) / ‖z‖ ^ 2 := by rw [fluxWeight_sq]; ring
    _ ≤ K * max Cφ 0 / 5 * (max Cj 0 * (max CT 0 * slowWeight z ^ (-4 : ℝ))) / ‖z‖ ^ 2 := by gcongr
    _ = K * max Cφ 0 / 5 * (max Cj 0 * max CT 0) * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := by rw [hell]; ring

end RadialFluxEstimates
end MonopoleEquations
