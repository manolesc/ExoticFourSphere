import MonopoleEquations.WeightedAnalysis.RadialFluxDecay
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialFluxEstimates
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem isRapidlyDecaying_potential_inner_gaugeAction [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus]
    [Fact WeightClassProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {φ : ℂ → ℝ} (hφ : IsRadialFluxCutoff φ) {ζ : ℂ → GaugeAlgebra}
    (hR : IsRapidlyDecaying (fun z => (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ζ z)) :
    IsRapidlyDecaying (fun z => lengthScale z * ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (potentialRe (D.warpedMetricAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z) (φ z • ζ z))) ∧
    IsRapidlyDecaying (fun z => lengthScale z * ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (potentialIm (D.warpedMetricAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z) (φ z • ζ z))) := by
  obtain ⟨-, hmul, -, -, htame, -, -, -, -, -, -, -, -, hFt, -⟩ := (Fact.out : WeightClassProperties)
  obtain ⟨-, -, -, -, -, -, hDD⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hWF, -⟩ := hDD D hD
  have hζ := contDiffOn_of_isRapidlyDecaying_smul hR
  set f : ℂ → GaugeAlgebra := fun z => (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ζ z with hfdef
  set u : ℂ → ℝ := fun z => (fluxWeight z)⁻¹ with hudef
  have hu : IsWeight u := isWeight_fluxWeight_and_inv.2
  have hweight : IsWeight (D.warpedMetricAt s).fiberWarpProduct := hFt _ hWF s
  obtain ⟨Cφ, hCφ⟩ := hφ.le_mul_rpow_doubledLengthScale
  have hkk : IsScaledDerivBounded 0 (fun z => (D.warpedMetricAt s).fiberWarpProduct z * φ z * (u z * u z)) := by
    refine htame _ 0 (max Cφ 0) (hmul _ _ (hmul _ _ hweight hφ.isWeight) (hmul _ _ hu hu)) fun z hz => ?_
    rw [Real.rpow_zero, mul_one]
    have hw := fluxWeight_pos z
    have hu2 : coshWeight z * doubledLengthScale z ^ (1 / 5 : ℝ) * (u z * u z) = 1 := by
      rw [← fluxWeight_sq]; simp only [hudef]; field_simp
    have hφ0 := (hφ.isWeight.pos z hz).le
    obtain ⟨-, -, hWW⟩ := one_le_fiberWarp_and_fiberWarpProduct_le_coshWeight hD s z
    have hW0 := (fiberWarpProduct_pos hD s z).le
    have huu : 0 ≤ u z * u z := mul_self_nonneg _
    have hl := Real.rpow_nonneg (doubledLengthScale_pos z).le (1 / 5 : ℝ)
    have hφb : φ z ≤ max Cφ 0 * doubledLengthScale z ^ (1 / 5 : ℝ) :=
      (hCφ z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)
    calc (D.warpedMetricAt s).fiberWarpProduct z * φ z * (u z * u z) ≤ coshWeight z * (max Cφ 0 * doubledLengthScale z ^ (1 / 5 : ℝ)) * (u z * u z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hWW hφb hφ0 (by linarith [one_le_coshWeight z])) huu
      _ = max Cφ 0 * (coshWeight z * doubledLengthScale z ^ (1 / 5 : ℝ) * (u z * u z)) := by ring
      _ = max Cφ 0 := by rw [hu2, mul_one]
  have hk : IsScaledDerivBounded 0 (fun z => -((D.warpedMetricAt s).fiberWarpProduct z * φ z * (u z * u z))) :=
    isScaledDerivBounded_of_eqOn (isScaledDerivBounded_clm_apply (-(ContinuousLinearMap.id ℝ ℝ)) hkk) (fun z _ => by simp)
  have hfR : IsRapidlyDecaying f := hR
  have hfs : ContDiffOn ℝ ∞ f originComplement := (hR 0).contDiffOn
  have hζz : ∀ w ∈ originComplement, ζ w = u w • f w := fun w _ => by
    simp only [hudef, hfdef, smul_smul]
    rw [show √(coshWeight w) * doubledLengthScale w ^ (1 / 10 : ℝ) = fluxWeight w from rfl, inv_mul_cancel₀ (fluxWeight_pos w).ne', one_smul]
  have hder : ∀ z ∈ originComplement, ∀ e : ℂ, fderiv ℝ ζ z e = u z • fderiv ℝ f z e + fderiv ℝ u z e • f z := by
    intro z hz e
    have hev : ζ =ᶠ[𝓝 z] fun w => u w • f w :=
      Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) hζz
    rw [hev.fderiv_eq]
    exact fderiv_smul_apply (differentiableAt_of_contDiffOn_of_isOpen hu.contDiffOn isOpen_puncturedPlane hz) (differentiableAt_of_contDiffOn_of_isOpen hfs isOpen_puncturedPlane hz) e
  have hexp : ∀ z : ℂ, ∀ x : GaugeAlgebra, Real.exp ((D.warpedMetricAt s).logConformalFactor z) • -(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • x) = -x := by
    intro z x
    rw [smul_neg, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  constructor
  · refine isRapidlyDecaying_mul_couplingWeightedInner_covDeriv (t := D.couplings) hfR hu hk (isScaledDerivBounded_lengthScale_smul_potential hD s).1 0 (fun z hz => ?_)
    have hv := infinitesimalGaugeAction_eq_mkField hD s hz (differentiableAt_of_contDiffOn_of_isOpen hζ isOpen_puncturedPlane hz)
    have hAtv : potentialRe (D.warpedMetricAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z = -(adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) := by
      unfold potentialRe; rw [hv]; exact hexp z _
    simp only
    rw [hAtv]
    unfold adjointCovDerivRe derivAlongReal
    rw [hder z hz, hζz z hz, show coordDirection 0 = 1 from rfl]
    exact mul_couplingWeightedInner_neg_smul_eq D.couplings _ _ _ _ _ (inv_ne_zero (fluxWeight_pos z).ne') _ _ _
  · refine isRapidlyDecaying_mul_couplingWeightedInner_covDeriv (t := D.couplings) hfR hu hk (isScaledDerivBounded_lengthScale_smul_potential hD s).2 1 (fun z hz => ?_)
    have hv := infinitesimalGaugeAction_eq_mkField hD s hz (differentiableAt_of_contDiffOn_of_isOpen hζ isOpen_puncturedPlane hz)
    have hAhv : potentialIm (D.warpedMetricAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z = -(adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) := by
      unfold potentialIm; rw [hv]; exact hexp z _
    simp only
    rw [hAhv]
    unfold adjointCovDerivIm derivAlongImag
    rw [hder z hz, hζz z hz, show coordDirection 1 = Complex.I from rfl]
    exact mul_couplingWeightedInner_neg_smul_eq D.couplings _ _ _ _ _ (inv_ne_zero (fluxWeight_pos z).ne') _ _ _

end RadialFluxEstimates
end MonopoleEquations
