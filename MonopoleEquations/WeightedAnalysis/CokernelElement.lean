import MonopoleEquations.WeightedAnalysis.CokernelSymmetry
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace CokernelSpanning

def cokernelElement (D : CouplingPath) (s : ℝ) (y : ℂ → EquationSpace) (z : ℂ) : EquationSpace := (lengthScale z ^ 2 * (D.warpedMetricAt s).volumeDensity z)⁻¹ • D.equationNormalization s z (y z)

theorem contDiffOn_of_isWeightFamily {F : ℝ → ℂ → ℝ} (hF : IsWeightFamily F) (s : ℝ) : ContDiffOn ℝ ∞ (F s) originComplement :=
  hF.contDiffOn.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨mem_univ _, hz⟩)

theorem contDiffOn_fieldNormalization [Fact WeightProperties] [Fact FieldComponentProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) : ContDiffOn ℝ ∞ (D.fieldNormalization s) originComplement := by
  obtain ⟨-, -, -, -, -, -, hwa, hwh, hwf, -⟩ := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  obtain ⟨L, hL⟩ := (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have : D.fieldNormalization s = fun z => (L (D.baseConnectionWeight s z, D.fiberConnectionWeight s z, D.spinorWeight s z)).comp (fieldCouplingScale D.sqrtTwiceCoupling) := by
    funext z; simp [ModelDeformationComplex.CouplingPath.fieldNormalization, hL]
  rw [this]
  exact (L.contDiff.comp_contDiffOn ((contDiffOn_of_isWeightFamily hwa s).prodMk ((contDiffOn_of_isWeightFamily hwh s).prodMk (contDiffOn_of_isWeightFamily hwf s)))).clm_comp
    contDiffOn_const

theorem contDiffOn_equationNormalization [Fact WeightProperties] [Fact FieldComponentProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) : ContDiffOn ℝ ∞ (D.equationNormalization s) originComplement := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hna, hnh, hnf, -⟩ := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  obtain ⟨L, hL⟩ := (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have : D.equationNormalization s = fun z => (L (D.baseConnectionDualWeight s z, D.fiberConnectionDualWeight s z, D.spinorDualWeight s z)).comp (equationCouplingScale D.invSqrtTwiceCoupling) := by
    funext z; simp [ModelDeformationComplex.CouplingPath.equationNormalization, hL]
  rw [this]
  exact (L.contDiff.comp_contDiffOn ((contDiffOn_of_isWeightFamily hna s).prodMk ((contDiffOn_of_isWeightFamily hnh s).prodMk (contDiffOn_of_isWeightFamily hnf s)))).clm_comp
    contDiffOn_const

theorem contDiffOn_volumeDensity [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) : ContDiffOn ℝ ∞ (D.warpedMetricAt s).volumeDensity originComplement := by
  obtain ⟨-, -, -, hτI, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hW, -⟩ := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  have hsm := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 (D.path.tauAt s) (hτI s).1).1
  have hσ : ContDiffOn ℝ ∞ (D.warpedMetricAt s).logConformalFactor originComplement := hsm.contDiffOn_logConformalFactor
  exact (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hσ)).mul (contDiffOn_of_isWeightFamily hW s)

theorem isWeight_lengthScale_and_pos_and_neg [Fact ScaleFunctionsProperties] : IsWeight lengthScale ∧ ∀ z, 0 < lengthScale z ∧ lengthScale (-z) = lengthScale z := by
  obtain ⟨-, -, h3, -, -, hell, -⟩ := (Fact.out : ScaleFunctionsProperties)
  exact ⟨hell, fun z => ⟨(h3 z).1, (h3 z).2.2.2.2.1⟩⟩

theorem contDiffOn_cokernelElement [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FieldComponentProperties] [Fact ScaleFunctionsProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
    (y : ℂ → EquationSpace) (hy : ContDiffOn ℝ ∞ y originComplement) : ContDiffOn ℝ ∞ (cokernelElement D s y) originComplement := by
  have he := isWeight_lengthScale_and_pos_and_neg.1.contDiffOn
  unfold cokernelElement
  have h1 : ContDiffOn ℝ ∞ (fun z => (lengthScale z ^ 2 * (D.warpedMetricAt s).volumeDensity z)⁻¹) originComplement :=
    ((he.pow 2).mul (contDiffOn_volumeDensity D hD s)).inv fun z hz =>
      (mul_pos (pow_pos (isWeight_lengthScale_and_pos_and_neg.2 z).1 2) (volumeDensity_pos D hD s z hz)).ne'
  have h2 : ContDiffOn ℝ ∞ (fun z => D.equationNormalization s z (y z)) originComplement := (contDiffOn_equationNormalization D hD s).clm_apply hy
  exact h1.smul h2

theorem cokernelElement_eq_symmetryAction_neg [Fact WeightProperties] [Fact FieldComponentProperties] [Fact ScaleFunctionsProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (y : ℂ → EquationSpace)
    (hy : ∀ z, y z = equationNegationSymmetry (y (-z))) (z : ℂ) : cokernelElement D s y z = equationSymmetryAction negationLift (cokernelElement D s y (-z)) := by
  unfold cokernelElement
  rw [hy z, equationNormalization_equationNegationSymmetry, ← equationNormalization_neg D hD s z, (isWeight_lengthScale_and_pos_and_neg.2 z).2.symm, ← volumeDensity_neg D hD s z, map_smul]
  rfl

theorem mem_puncturedPlane_iff {z : ℂ} : z ∈ originComplement ↔ z ≠ 0 := by simp [WeightedPuncturedPlane.originComplement]

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := by
  rw [ae_iff]
  have : {a : ℂ | ¬ a ∈ originComplement} = {0} := by ext; simp [WeightedPuncturedPlane.originComplement]
  rw [this]; exact measure_singleton 0

theorem exists_variation_eq_of_hasCompactSupport [Fact RealizationFieldEquationFormulas] [Fact StandardScaleOperatorBounds] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact FieldComponentProperties] [Fact ScaleFunctionsProperties]
    (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (hM : D.IsConcreteRealization 𝒮) (s : ℝ) (v : ℂ → FieldSpace) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ originComplement) (he : ∀ z, v z = fieldSymmetryAction negationLift (v (-z))) :
    ∃ w : rapidEquivariantSubmodule fieldNegationSymmetry, D.variation s w.1 = v := by
  have hinv : ∀ z ∈ originComplement, (D.fieldNormalization s z).IsInvertible := fun z hz =>
    (((Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s 0).2.2.2 z hz).1
  set f : ℂ → FieldSpace := fun z => (D.fieldNormalization s z).inverse (v z) with hf
  have hfsm : ContDiffOn ℝ ∞ f originComplement := by
    intro z hz
    obtain ⟨e, he'⟩ := hinv z hz
    have h1 : ContDiffAt ℝ ∞ (D.fieldNormalization s) z := (contDiffOn_fieldNormalization D hD s).contDiffAt (isOpen_puncturedPlane.mem_nhds hz)
    have h2 : ContDiffAt ℝ ∞ (fun z => (D.fieldNormalization s z).inverse) z := by
      have := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
      rw [he'] at this
      exact this.comp z h1
    exact (h2.clm_apply hv.contDiffAt).contDiffWithinAt
  obtain ⟨-, -, -, -, -, -, hrho, -⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (hrho.contDiffOn.continuousOn.mono hs)
  have hR : IsRapidlyDecaying f := ((Fact.out : ScaledDerivBoundedCalculus) FieldSpace FieldSpace FieldSpace).2.2.2.2.2.2.2.1 f C hfsm fun z _ hlt => by
    have : z ∉ tsupport v := fun hm => by
      have := hC z hm; rw [Real.norm_eq_abs] at this; linarith [le_abs_self (slowWeight z)]
    simp [hf, image_eq_zero_of_notMem_tsupport this]
  have heq : ∀ z ∈ originComplement, f z = fieldNegationSymmetry (f (-z)) := fun z hz => by
    have hz' : -z ∈ originComplement := mem_puncturedPlane_iff.2 (neg_ne_zero.mpr (mem_puncturedPlane_iff.1 hz))
    apply (hinv z hz).bijective.1
    simp only [hf]
    rw [(hinv z hz).self_apply_inverse, fieldNormalization_fieldNegationSymmetry, ← fieldNormalization_neg D hD s z, (hinv (-z) hz').self_apply_inverse]
    exact he z
  obtain ⟨w, hw⟩ := ((Fact.out : StandardScaleOperatorBounds) FieldSpace fieldNegationSymmetry 𝒮.configScale hM.configScale_isStandard FieldSpace fieldNegationSymmetry 𝒮.configScale hM.configScale_isStandard).2.1 f hR heq
  refine ⟨w, funext fun z => ?_⟩
  by_cases hz : z = 0
  · subst hz
    have h0 : w.1 0 = 0 := w.2.2.1
    have hv0 : v 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => hs h rfl
    simp [ModelDeformationComplex.CouplingPath.variation, h0, hv0]
  · have hzO : z ∈ originComplement := mem_puncturedPlane_iff.2 hz
    simp only [ModelDeformationComplex.CouplingPath.variation, hw hzO, hf]
    exact (hinv z hzO).self_apply_inverse _

theorem inner_eq_integral_cokernelElement [Fact FieldComponentProperties] [Fact WeightProperties] [Fact ScaleFunctionsProperties] (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (hM : D.IsConcreteRealization 𝒮)
    (s : ℝ) (a y : rapidEquivariantSubmodule equationNegationSymmetry) (A : ℂ → EquationSpace) (hA : ∀ z ∈ originComplement, a.1 z = D.equationNormalization s z (A z)) :
    𝒮.equationScale.innerForm 0 a y = ∫ z, ⟪A z, cokernelElement D s y.1 z⟫ * (D.warpedMetricAt s).volumeDensity z := by
  rw [hM.equationScale_isStandard.inner_zero_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_puncturedPlane] with z hz
  rw [hA z hz, inner_equationNormalization_left]
  unfold cokernelElement
  rw [real_inner_smul_right]
  have h1 := (isWeight_lengthScale_and_pos_and_neg.2 z).1
  have h2 := volumeDensity_pos D hD s z hz
  field_simp

theorem configuration_eq_fieldSymmetryAction_neg [Fact FrameChangeActionProperties] [Fact FieldComponentProperties] [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
    (u : rapidEquivariantSubmodule fieldNegationSymmetry) (z : ℂ) : D.configuration s u.1 z = fieldSymmetryAction negationLift (D.configuration s u.1 (-z)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hev⟩ :=
    (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  have hσ : (warpedMetric (D.path.tauAt s)).logConformalFactor (-z) = (warpedMetric (D.path.tauAt s)).logConformalFactor z := (hev s z).2.2.2.2.2.2.2.2.1
  have hχ : PlanarFieldEquations.radialCutoff (-z) = PlanarFieldEquations.radialCutoff z := ((Fact.out : InterpolatedMetricFamilyProperties).2.1 z).2.2.2.2.1
  have hu : u.1 z = fieldNegationSymmetry (u.1 (-z)) := u.2.2.2 z
  simp only [ModelDeformationComplex.CouplingPath.configuration, ModelDeformationComplex.CouplingPath.variation, ModelDeformationComplex.CouplingPath.referenceConfigurationAt, Pi.add_apply, map_add]
  rw [referenceConfiguration_eq_fieldSymmetryAction_neg _ _ z hσ hχ, hu, fieldNormalization_fieldNegationSymmetry, ← fieldNormalization_neg D hD s z]; rfl

theorem exists_contDiff_integral_mul_pos (ψ : ℂ → ℝ) (z₀ : ℂ) (U : Set ℂ) (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hψ : ContinuousOn ψ U)
    (hpos : 0 < ψ z₀) : ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ z, φ z ≠ 0 → z ∈ U) ∧
      Integrable (fun z => φ z * ψ z) ∧ 0 < ∫ z, φ z * ψ z := by
  have hn : U ∩ ψ ⁻¹' Ioi 0 ∈ 𝓝 z₀ := inter_mem (hU.mem_nhds hz₀)
    ((hψ.continuousAt (hU.mem_nhds hz₀)).preimage_mem_nhds (Ioi_mem_nhds hpos))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hn
  let b : ContDiffBump z₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hbo : b.rOut = r / 2 := rfl
  have hsupp : ∀ z, b z ≠ 0 → z ∈ Metric.ball z₀ r := fun z hz => by
    have : z ∈ Function.support b := hz
    rw [b.support_eq] at this
    exact Metric.ball_subset_ball (by rw [hbo]; linarith) this
  have hcont : Continuous (fun z => b z * ψ z) := by
    refine ContinuousOn.continuous_of_tsupport_subset (s := Metric.ball z₀ r) ?_ Metric.isOpen_ball ?_
    · exact b.continuous.continuousOn.mul (hψ.mono fun z hz => (hball hz).1)
    · refine (tsupport_mul_subset_left).trans ?_
      rw [b.tsupport_eq]; exact Metric.closedBall_subset_ball (by rw [hbo]; linarith)
  have hcs : HasCompactSupport (fun z => b z * ψ z) := b.hasCompactSupport.mul_right
  refine ⟨b, b.contDiff, fun z hz => (hball (hsupp z hz)).1, hcont.integrable_of_hasCompactSupport hcs, ?_⟩
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs (fun z => ?_) (x := z₀) ?_
  · by_cases h : b z = 0
    · simp [h]
    · exact mul_nonneg b.nonneg (le_of_lt (hball (hsupp z h)).2)
  · rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
    simpa using hpos.ne'

end CokernelSpanning
end MonopoleEquations
