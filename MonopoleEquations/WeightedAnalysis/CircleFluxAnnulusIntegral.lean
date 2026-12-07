import MonopoleEquations.WeightedAnalysis.CircleFluxAngularTransport
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace CircleFluxIntegral
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem eventually_norm_lt_of_norm_lt {z : ℂ} {c : ℝ} (h : ‖z‖ < c) : ∀ᶠ x in 𝓝 z, ‖x‖ < c :=
  continuous_norm.continuousAt.eventually_lt continuousAt_const h

theorem eventually_lt_norm_of_lt_norm {z : ℂ} {c : ℝ} (h : c < ‖z‖) : ∀ᶠ x in 𝓝 z, c < ‖x‖ :=
  continuousAt_const.eventually_lt continuous_norm.continuousAt h

theorem integral_derivAlongReal_add_derivAlongImag_eq_zero [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] {g₁ g₂ : ℂ → ℝ} (h1 : ContDiffOn ℝ ∞ g₁ originComplement)
    (h2 : ContDiffOn ℝ ∞ g₂ originComplement) {a b : ℝ} (ha : 0 < a) (s1 : ∀ z ∈ originComplement, ‖z‖ < a ∨ b < ‖z‖ → g₁ z = 0)
    (s2 : ∀ z ∈ originComplement, ‖z‖ < a ∨ b < ‖z‖ → g₂ z = 0) :
    Integrable (fun z => derivAlongReal g₁ z + derivAlongImag g₂ z) ∧ ∫ z, (derivAlongReal g₁ z + derivAlongImag g₂ z) = 0 := by
  have hell : IsWeight lengthScale := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1
  have r1 : IsRapidlyDecaying (fun z => lengthScale z * g₁ z) :=
    isRapidlyDecaying_of_eq_zero_outside_annulus (b := b) (hell.contDiffOn.mul h1) ha fun z hz h => by simp [s1 z hz h]
  have r2 : IsRapidlyDecaying (fun z => lengthScale z * g₂ z) :=
    isRapidlyDecaying_of_eq_zero_outside_annulus (b := b) (hell.contDiffOn.mul h2) ha fun z hz h => by simp [s2 z hz h]
  obtain ⟨i1, e1⟩ := (Fact.out : IntegralDerivVanishes).1 g₁ 1 r1
  obtain ⟨i2, e2⟩ := (Fact.out : IntegralDerivVanishes).1 g₂ Complex.I r2
  refine ⟨i1.add i2, ?_⟩
  simp only [derivAlongReal, derivAlongImag]
  rw [integral_add i1 i2, e1, e2, add_zero]

variable (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
include hD
variable [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] [Fact TipParallelSectionProperties] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus]
  [Fact IntegralDerivVanishes] [Fact GaugeFixingIntegrationByParts]

theorem continuousOn_volumeDensity : ContinuousOn (D.warpedMetricAt s).volumeDensity originComplement :=
  ((Real.contDiff_exp.comp_contDiffOn ((warpedMetricAt_isSmoothPositiveOn D hD s).contDiffOn_logConformalFactor.const_smul (2 : ℝ))).mul (contDiffOn_fiberWarpProduct D hD s)).continuousOn

theorem contDiffOn_potentialRe {v : ℂ → FieldSpace} (hv : ContDiffOn ℝ ∞ v originComplement) : ContDiffOn ℝ ∞ (potentialRe (D.warpedMetricAt s) v) originComplement :=
  (Real.contDiff_exp.comp_contDiffOn (warpedMetricAt_isSmoothPositiveOn D hD s).contDiffOn_logConformalFactor).smul ((connectionComponent 0).contDiff.comp_contDiffOn hv)

theorem contDiffOn_potentialIm {v : ℂ → FieldSpace} (hv : ContDiffOn ℝ ∞ v originComplement) : ContDiffOn ℝ ∞ (potentialIm (D.warpedMetricAt s) v) originComplement :=
  (Real.contDiff_exp.comp_contDiffOn (warpedMetricAt_isSmoothPositiveOn D hD s).contDiffOn_logConformalFactor).smul ((connectionComponent 2).contDiff.comp_contDiffOn hv)

theorem integral_gaugeFixing_add_fieldPairing_eq_zero {v : ℂ → FieldSpace} {ξ : ℂ → GaugeAlgebra} (hv : ContDiffOn ℝ ∞ v originComplement) (hξ : ContDiffOn ℝ ∞ ξ originComplement) {a b : ℝ}
    (ha : 0 < a) (hsupp : ∀ z ∈ originComplement, ‖z‖ < a ∨ b < ‖z‖ → v z = 0 ∨ ξ z = 0) :
    Integrable (fun z => (couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) v z) (ξ z) + fieldPairing D.couplings (v z) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z)) *
      (D.warpedMetricAt s).volumeDensity z) ∧
    ∫ z, (couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) v z) (ξ z) + fieldPairing D.couplings (v z) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z)) *
      (D.warpedMetricAt s).volumeDensity z = 0 := by
  have hg1 : ContDiffOn ℝ ∞ (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialRe (D.warpedMetricAt s) v x) (ξ x)) originComplement :=
    (contDiffOn_fiberWarpProduct D hD s).mul (contDiffOn_couplingWeightedInner D.couplings (contDiffOn_potentialRe D hD s hv) hξ)
  have hg2 : ContDiffOn ℝ ∞ (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialIm (D.warpedMetricAt s) v x) (ξ x)) originComplement :=
    (contDiffOn_fiberWarpProduct D hD s).mul (contDiffOn_couplingWeightedInner D.couplings (contDiffOn_potentialIm D hD s hv) hξ)
  obtain ⟨hi, h0⟩ := integral_derivAlongReal_add_derivAlongImag_eq_zero hg1 hg2 ha
    (fun z hz h => by
      rcases hsupp z hz h with h' | h' <;> simp [potentialRe, h', couplingWeightedInner_zero_left, couplingWeightedInner_zero_right])
    (fun z hz h => by
      rcases hsupp z hz h with h' | h' <;> simp [potentialIm, h', couplingWeightedInner_zero_left, couplingWeightedInner_zero_right])
  have hae : (fun z => (couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) v z) (ξ z) + fieldPairing D.couplings (v z) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z)) *
      (D.warpedMetricAt s).volumeDensity z) =ᵐ[volume] fun z => -(derivAlongReal (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialRe (D.warpedMetricAt s) v x) (ξ x)) z +
        derivAlongImag (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialIm (D.warpedMetricAt s) v x) (ξ x)) z) := by
    filter_upwards [ae_ne_zero] with z hz
    exact (Fact.out : GaugeFixingIntegrationByParts) D hD s (D.referenceConfigurationAt s) v ξ (contDiffOn_referenceConfigurationAt D hD s) hv hξ z hz
  refine ⟨hi.neg.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_neg, h0, neg_zero]

theorem contDiffOn_cutoff_smul_angularTransport {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) : ContDiffOn ℝ ∞ (fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) originComplement :=
  contDiff_cutoff.contDiffOn.smul (contDiffOn_gaugeAlgebraAngularTransport D hD hp)

theorem infinitesimalGaugeAction_cutoff_transport_eq_zero_off_annulus {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) (h : ‖z‖ < 1 / 2 ∨ 1 < ‖z‖) :
    planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z = 0 := by
  rcases h with h | h
  · have hev : (fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) =ᶠ[𝓝 z] fun x => (fun _ : ℂ => (1 : ℝ)) x • D.gaugeAlgebraAngularTransport p x := by
      filter_upwards [eventually_norm_lt_of_norm_lt h] with x hx
      simp [cutoff_eq_one_of_norm_le hx.le]
    rw [infinitesimalGaugeAction_smul_transport_eq D hD s hp hz h.le (differentiableAt_const _) hev]
    rw [show derivAlongReal (fun _ : ℂ => (1 : ℝ)) z = 0 by simp [derivAlongReal], show derivAlongImag (fun _ : ℂ => (1 : ℝ)) z = 0 by simp [derivAlongImag]]
    simp only [mul_zero, neg_zero, zero_smul]
    exact mkField_vec_zero
  · apply infinitesimalGaugeAction_eq_zero_of_eventuallyEq_zero D hD s hz
    filter_upwards [eventually_lt_norm_of_lt_norm h] with x hx
    simp [cutoff_eq_zero_of_one_le_norm hx.le]

theorem continuousOn_fiberWarpProduct_mul_inner_transport {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement) :
    ContinuousOn (fun z => (D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (D.gaugeAlgebraAngularTransport p z)) originComplement :=
  (contDiffOn_fiberWarpProduct D hD s).continuousOn.mul (continuousOn_couplingWeightedInner D.couplings
    ((hζ.continuousOn_fderiv_of_isOpen isOpen_puncturedPlane (by simp)).clm_apply continuousOn_id) (contDiffOn_gaugeAlgebraAngularTransport D hD hp).continuousOn)

theorem continuousOn_radial_div_norm_mul_inner_transport {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement) {B : ℝ → ℝ} (hB : Continuous B) :
    ContinuousOn (fun z => B ‖z‖ / ‖z‖ * ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (D.gaugeAlgebraAngularTransport p z))) originComplement :=
  (((hB.comp continuous_norm).continuousOn.div continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 hz)).mul
    (continuousOn_fiberWarpProduct_mul_inner_transport D hD s hp hζ)

theorem integral_fieldPairing_cutoff_transport_eq_zero {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement)
    (hhyp : ∫ z, couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) (ζ z) *
      (D.warpedMetricAt s).volumeDensity z = 0) :
    Integrable (fun z => fieldPairing D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) *
      (D.warpedMetricAt s).volumeDensity z) ∧
    ∫ z, fieldPairing D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) *
      (D.warpedMetricAt s).volumeDensity z = 0 := by
  have hw : ContDiffOn ℝ ∞ (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) originComplement := contDiffOn_infinitesimalGaugeAction D hD s (contDiffOn_cutoff_smul_angularTransport D hD hp)
  have hv : ContDiffOn ℝ ∞ (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) originComplement := contDiffOn_infinitesimalGaugeAction D hD s hζ
  obtain ⟨hi, h0⟩ := integral_gaugeFixing_add_fieldPairing_eq_zero D hD s hw hζ (a := 1 / 2) (b := 1) (by norm_num)
    fun z hz h => Or.inl (infinitesimalGaugeAction_cutoff_transport_eq_zero_off_annulus D hD s hp hz h)
  have hB : Integrable (fun z => fieldPairing D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z)
      (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) * (D.warpedMetricAt s).volumeDensity z) :=
    integrable_of_eq_zero_outside_annulus ((continuousOn_fieldPairing D.couplings hv.continuousOn hw.continuousOn).mul (continuousOn_volumeDensity D hD s))
      (a := 1 / 2) (b := 1) (by norm_num) fun z hz h => by
        rw [infinitesimalGaugeAction_cutoff_transport_eq_zero_off_annulus D hD s hp hz h, fieldPairing_zero_right, zero_mul]
  have hB' : Integrable (fun z => fieldPairing D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z)
      (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) * (D.warpedMetricAt s).volumeDensity z) := by
    refine hB.congr (Eventually.of_forall fun z => ?_)
    dsimp only; rw [fieldPairing_comm]
  have hA : Integrable (fun z => couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s)
      (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) (ζ z) * (D.warpedMetricAt s).volumeDensity z) := by
    refine (hi.sub hB').congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]; ring
  refine ⟨hB, ?_⟩
  have hsum : ∫ z, (couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s)
      (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) (ζ z) * (D.warpedMetricAt s).volumeDensity z +
      fieldPairing D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) * (D.warpedMetricAt s).volumeDensity z) = 0 := by
    rw [← h0]; congr 1; ext z; ring
  rw [integral_add hA hB', hhyp, zero_add] at hsum
  rw [← hsum]
  congr 1; ext z; rw [fieldPairing_comm]

theorem integral_annulusFlux_eq_zero {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement)
    (hg : ∀ z ∈ originComplement, gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z = 0)
    (hhyp : ∫ z, couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) (ζ z) *
      (D.warpedMetricAt s).volumeDensity z = 0) {ε r₀ : ℝ} (hε : 0 < ε) (hεr : ε < r₀) (hr : r₀ < 1 / 2) :
    Integrable (fun z => deriv (smoothTransitionBetween ε r₀) ‖z‖ / ‖z‖ * ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (D.gaugeAlgebraAngularTransport p z))) ∧
    ∫ z, deriv (smoothTransitionBetween ε r₀) ‖z‖ / ‖z‖ * ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (D.gaugeAlgebraAngularTransport p z)) = 0 := by
  have hv : ContDiffOn ℝ ∞ (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) originComplement := contDiffOn_infinitesimalGaugeAction D hD s hζ
  have hξ₀ := contDiffOn_cutoff_smul_angularTransport D hD hp
  have hξ₁ : ContDiffOn ℝ ∞ (fun x => smoothTransitionBetween ε r₀ ‖x‖ • (diskCutoff x • D.gaugeAlgebraAngularTransport p x)) originComplement :=
    (contDiffOn_comp_norm (contDiff_smoothTransitionBetween ε r₀)).smul hξ₀
  obtain ⟨hi, h0⟩ := integral_gaugeFixing_add_fieldPairing_eq_zero D hD s hv hξ₁ (a := ε) (b := 1) hε fun z hz h => Or.inr (by
    rcases h with h | h
    · simp [smoothTransitionBetween_eq_zero_of_le hεr h.le]
    · simp [cutoff_eq_zero_of_one_le_norm h.le])
  obtain ⟨hiw, h0w⟩ := integral_fieldPairing_cutoff_transport_eq_zero D hD s hp hζ hhyp
  have hbd : ∀ r, DifferentiableAt ℝ (smoothTransitionBetween ε r₀) r := fun r => ((contDiff_smoothTransitionBetween ε r₀).differentiable (by simp)) r
  have hpt : ∀ z ∈ originComplement, deriv (smoothTransitionBetween ε r₀) ‖z‖ / ‖z‖ * ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (D.gaugeAlgebraAngularTransport p z)) =
      (couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z) (smoothTransitionBetween ε r₀ ‖z‖ • (diskCutoff z • D.gaugeAlgebraAngularTransport p z)) +
        fieldPairing D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => smoothTransitionBetween ε r₀ ‖x‖ • (diskCutoff x • D.gaugeAlgebraAngularTransport p x)) z)) *
        (D.warpedMetricAt s).volumeDensity z -
      fieldPairing D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) * (D.warpedMetricAt s).volumeDensity z := by
    intro z hz
    rw [hg z hz, couplingWeightedInner_zero_left, zero_add]
    have hζd : DifferentiableAt ℝ ζ z := (hζ.contDiffAt (puncturedPlane_mem_nhds hz)).differentiableAt (by simp)
    by_cases h : ‖z‖ < 1 / 2
    · have hev : (fun x => smoothTransitionBetween ε r₀ ‖x‖ • (diskCutoff x • D.gaugeAlgebraAngularTransport p x)) =ᶠ[𝓝 z] fun x => smoothTransitionBetween ε r₀ ‖x‖ • D.gaugeAlgebraAngularTransport p x := by
        filter_upwards [eventually_norm_lt_of_norm_lt h] with x hx
        simp [cutoff_eq_one_of_norm_le hx.le]
      rw [fieldPairing_mul_volumeDensity_radial_smul_transport D hD s hp hz h.le hζd (hbd _) hev, infinitesimalGaugeAction_cutoff_transport_eq_zero_off_annulus D hD s hp hz (Or.inl h), fieldPairing_zero_right, zero_mul,
        sub_zero]
    · push_neg at h
      have hev : (fun x => smoothTransitionBetween ε r₀ ‖x‖ • (diskCutoff x • D.gaugeAlgebraAngularTransport p x)) =ᶠ[𝓝 z] fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x := by
        filter_upwards [eventually_lt_norm_of_lt_norm (show r₀ < ‖z‖ by linarith)] with x hx
        simp [smoothTransitionBetween_eq_one_of_le hεr hx.le]
      rw [infinitesimalGaugeAction_congr_of_eventuallyEq D hD s hz hev ((hξ₀.contDiffAt (puncturedPlane_mem_nhds hz)).differentiableAt (by simp)),
        deriv_smoothTransitionBetween_eq_zero hεr (Or.inr (by linarith)), zero_div, zero_mul, sub_self]
  have hae : (fun z => deriv (smoothTransitionBetween ε r₀) ‖z‖ / ‖z‖ * ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (D.gaugeAlgebraAngularTransport p z))) =ᵐ[volume]
      fun z => (couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z) (smoothTransitionBetween ε r₀ ‖z‖ • (diskCutoff z • D.gaugeAlgebraAngularTransport p z)) +
        fieldPairing D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => smoothTransitionBetween ε r₀ ‖x‖ • (diskCutoff x • D.gaugeAlgebraAngularTransport p x)) z)) *
        (D.warpedMetricAt s).volumeDensity z -
      fieldPairing D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) * (D.warpedMetricAt s).volumeDensity z := by
    filter_upwards [ae_ne_zero] with z hz using hpt z hz
  refine ⟨(hi.sub hiw).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub hi hiw, h0, h0w, sub_zero]

end CircleFluxIntegral
end MonopoleEquations
