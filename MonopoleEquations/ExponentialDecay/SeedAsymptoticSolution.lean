import MonopoleEquations.ExponentialDecay.LogRadialCutoffProperties
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LogarithmicCutoffEstimates
open PlanarFieldEquations

structure SeedAsymptoticSolution (t₀ t' τ : ℝ) (c : ℂ → FieldSpace) (R C : ℝ) : Prop where
  one_le_firstCoupling : 1 ≤ t₀
  two_lt_secondCoupling : 2 < t'
  param_mem_Icc : τ ∈ Set.Icc (0 : ℝ) 1
  two_le_radius : 2 ≤ R
  contDiffOn : ContDiffOn ℝ ∞ c puncturedPlane
  eq_seed_of_le_norm : ∀ z : ℂ, R ≤ ‖z‖ → c z = hyperbolicProductSeed z
  fieldEquations_eq_zero : ∀ z ∈ puncturedPlane, ‖z‖ < 2 → fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c z = 0
  norm_le_of_norm_le_one : ∀ z ∈ puncturedPlane, ‖z‖ ≤ 1 → ‖spinorField c z‖ ≤ C ∧ ‖firstFiberPotential c z‖ ≤ C ∧ ‖secondFiberPotential c z‖ ≤ C ∧
    ‖adjointCovDerivAngular (warpedMetric τ) c (secondFiberPotential c) z‖ ≤ C * ‖z‖ ^ (1 / 3 : ℝ)

def seedCurrentRe (z : ℂ) : ℝ := 3 * Real.sinh z.re * Real.cosh z.im
def warpedCurrentRe (t₀ t' τ : ℝ) (c : ℂ → FieldSpace) : ℂ → ℝ := sumOfSquaresCurrentRe (doubletCouplings t₀ t') (warpedMetric τ) c
def warpedCurrentIm (t₀ t' τ : ℝ) (c : ℂ → FieldSpace) : ℂ → ℝ := sumOfSquaresCurrentIm (doubletCouplings t₀ t') (warpedMetric τ) c
def relativeCurrentRe (t₀ t' τ : ℝ) (c : ℂ → FieldSpace) (z : ℂ) : ℝ := warpedCurrentRe t₀ t' τ c z - seedCurrentRe z
def relativeCurrentDiv (t₀ t' τ : ℝ) (c : ℂ → FieldSpace) (z : ℂ) : ℝ := derivAlongReal (relativeCurrentRe t₀ t' τ c) z + derivAlongImag (warpedCurrentIm t₀ t' τ c) z
def spinorNormSq (c : ℂ → FieldSpace) (z : ℂ) : ℝ := ‖spinorField c z‖ ^ 2
def equationNormSqDensity (t₀ t' τ : ℝ) (c : ℂ → FieldSpace) (z : ℂ) : ℝ :=
  equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c z) * (warpedMetric τ).volumeDensity z
def crossTermRe (t₀ t' τ : ℝ) (c : ℂ → FieldSpace) (z : ℂ) : ℝ :=
  4 * couplingWeightedInner (doubletCouplings t₀ t') (weightedFirstFiberPotential (warpedMetric τ) c z) (adjointCovDerivIm (warpedMetric τ) c (weightedSecondFiberPotential (warpedMetric τ) c) z)
def crossTermIm (t₀ t' τ : ℝ) (c : ℂ → FieldSpace) (z : ℂ) : ℝ :=
  -4 * couplingWeightedInner (doubletCouplings t₀ t') (weightedFirstFiberPotential (warpedMetric τ) c z) (adjointCovDerivRe (warpedMetric τ) c (weightedSecondFiberPotential (warpedMetric τ) c) z)

theorem warpedMetric_isSmoothPositiveOn_and_eq_cosh [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (warpedMetric τ).IsSmoothPositiveOn puncturedPlane ∧ ContDiff ℝ ∞ (warpedMetric τ).firstFiberWarp ∧ ContDiff ℝ ∞ (warpedMetric τ).secondFiberWarp ∧
    (∀ z : ℂ, 1 ≤ ‖z‖ → (warpedMetric τ).logConformalFactor z = 0 ∧ (warpedMetric τ).firstFiberWarp z = Real.cosh z.re ∧ (warpedMetric τ).secondFiberWarp z = Real.cosh z.im) ∧
    (∀ z, 1 ≤ (warpedMetric τ).firstFiberWarp z ∧ 1 ≤ (warpedMetric τ).secondFiberWarp z) := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  obtain ⟨h1, h2, h3, -, h5⟩ := h τ hτ
  exact ⟨h1, h2, h3, fun z hz => (h5 z).1 hz, fun z => ⟨(h5 z).2.2.2.2.1, (h5 z).2.2.2.2.2.1⟩⟩

theorem contDiff_seedCurrentRe : ContDiff ℝ ∞ seedCurrentRe :=
  (contDiff_const.mul (Real.contDiff_sinh.comp contDiff_re)).mul (Real.contDiff_cosh.comp contDiff_im)

theorem derivAlongReal_seedCurrentRe (z : ℂ) : derivAlongReal seedCurrentRe z = 3 * coshWeight z := by
  have hs := derivAlong_comp (Real.hasDerivAt_sinh z.re) ((contDiff_re.differentiable (by simp)) z)
  have hc := derivAlong_comp (Real.hasDerivAt_cosh z.im) ((contDiff_im.differentiable (by simp)) z)
  have d1 : DifferentiableAt ℝ (fun y : ℂ => 3 * Real.sinh y.re) z :=
    (differentiableAt_const _).mul ((Real.contDiff_sinh.comp contDiff_re).differentiable (by simp) z)
  have d2 : DifferentiableAt ℝ (fun y : ℂ => Real.cosh y.im) z :=
    (Real.contDiff_cosh.comp contDiff_im).differentiable (by simp) z
  have h1 := derivAlong_mul d1 d2
  have h2 := derivAlong_mul (f := fun _ => (3 : ℝ)) (g := fun y : ℂ => Real.sinh y.re) (differentiableAt_const _)
    ((Real.contDiff_sinh.comp contDiff_re).differentiable (by simp) z)
  rw [show seedCurrentRe = fun y => (3 * Real.sinh y.re) * Real.cosh y.im from rfl, h1.1, h2.1, hs.1, hc.1]
  simp only [derivAlong_const, (derivAlong_re z).1, (derivAlong_im z).1, coshWeight]; ring

theorem continuousOn_derivAlong_of_contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ → E}
    (hF : ContDiffOn ℝ ∞ F puncturedPlane) : ContinuousOn (derivAlongReal F) puncturedPlane ∧ ContinuousOn (derivAlongImag F) puncturedPlane := by
  have h := hF.continuousOn_fderiv_of_isOpen isOpen_puncturedPlane (by simp)
  exact ⟨h.clm_apply continuousOn_const, h.clm_apply continuousOn_const⟩

theorem differentiableAt_of_contDiffOn_puncturedPlane {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ → E}
    (hF : ContDiffOn ℝ ∞ F puncturedPlane) {z : ℂ} (hz : z ∈ puncturedPlane) : DifferentiableAt ℝ F z :=
  (hF.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem contDiffOn_secondFiberPotential {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) : ContDiffOn ℝ ∞ (secondFiberPotential c) puncturedPlane :=
  ((piLpProj GaugeAlgebra 3).comp (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)).contDiff.comp_contDiffOn hc
theorem contDiffOn_spinorField {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) : ContDiffOn ℝ ∞ (spinorField c) puncturedPlane :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
theorem contDiffOn_spinorNormSq {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) : ContDiffOn ℝ ∞ (spinorNormSq c) puncturedPlane :=
  (contDiffOn_spinorField hc).norm_sq ℝ

theorem warpedCurrent_eq_seed_of_lt_norm [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] {t₀ t' τ C R : ℝ} {c : ℂ → FieldSpace} (h : SeedAsymptoticSolution t₀ t' τ c R C)
    {z : ℂ} (hz : R < ‖z‖) : fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c z = 0 ∧ warpedCurrentRe t₀ t' τ c z = seedCurrentRe z ∧ warpedCurrentIm t₀ t' τ c z = 0 := by
  obtain ⟨-, -, -, hmz, -⟩ := warpedMetric_isSmoothPositiveOn_and_eq_cosh h.param_mem_Icc
  have hloc : ∀ᶠ x in 𝓝 z, (warpedMetric τ).logConformalFactor x = hyperbolicPlaneProductMetric.logConformalFactor x ∧ (warpedMetric τ).firstFiberWarp x = hyperbolicPlaneProductMetric.firstFiberWarp x ∧ (warpedMetric τ).secondFiberWarp x = hyperbolicPlaneProductMetric.secondFiberWarp x ∧
      c x = hyperbolicProductSeed x := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with x hx
    have hx' : R < ‖x‖ := hx
    have h1 : 1 ≤ ‖x‖ := by linarith [h.two_le_radius]
    obtain ⟨e1, e2, e3⟩ := hmz x h1
    exact ⟨e1, e2, e3, h.eq_seed_of_le_norm x hx'.le⟩
  obtain ⟨-, -, -, -, hS, -, hL⟩ := (Fact.out : SeedReferenceProperties)
  obtain ⟨hl, -⟩ := hL (warpedMetric τ) hyperbolicPlaneProductMetric c hyperbolicProductSeed z hloc
  obtain ⟨he, hx, hh⟩ := hl (doubletCouplings t₀ t')
  obtain ⟨s1, -, -, -, s5, hseed⟩ := hS t₀ t' z
  exact ⟨he.trans s1, hx.trans (by rw [s5]; simp [seedCurrentRe]), hh.trans hseed⟩

theorem relativeCurrent_eq_zero_of_lt_norm [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] {t₀ t' τ C R : ℝ} {c : ℂ → FieldSpace} (h : SeedAsymptoticSolution t₀ t' τ c R C)
    {z : ℂ} (hz : R < ‖z‖) : relativeCurrentRe t₀ t' τ c z = 0 ∧ warpedCurrentIm t₀ t' τ c z = 0 ∧ relativeCurrentDiv t₀ t' τ c z = 0 ∧
      equationNormSqDensity t₀ t' τ c z = 0 := by
  have hev : ∀ᶠ x in 𝓝 z, relativeCurrentRe t₀ t' τ c x = 0 ∧ warpedCurrentIm t₀ t' τ c x = 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with x hx
    obtain ⟨-, e2, e3⟩ := warpedCurrent_eq_seed_of_lt_norm h hx
    exact ⟨by simp [relativeCurrentRe, e2], e3⟩
  have e1 : relativeCurrentRe t₀ t' τ c =ᶠ[𝓝 z] fun _ => 0 := hev.mono fun x hx => hx.1
  have e2 : warpedCurrentIm t₀ t' τ c =ᶠ[𝓝 z] fun _ => 0 := hev.mono fun x hx => hx.2
  obtain ⟨f1, -, -⟩ := warpedCurrent_eq_seed_of_lt_norm h hz
  refine ⟨hev.self_of_nhds.1, hev.self_of_nhds.2, ?_, ?_⟩
  · simp [relativeCurrentDiv, (derivAlong_congr_of_eventuallyEq e1).1, (derivAlong_congr_of_eventuallyEq e2).2, derivAlong_const]
  · simp [equationNormSqDensity, f1, equationWeightedNormSq, couplingWeightedNormSq]

theorem contDiffOn_warpedCurrent_and_defectVolumeDensity_eq [Fact PointwiseSumOfSquaresIdentity] [Fact InterpolatedMetricFamilyProperties] {t₀ t' τ C R : ℝ} {c : ℂ → FieldSpace} (h : SeedAsymptoticSolution t₀ t' τ c R C) :
    ContDiffOn ℝ ∞ (warpedCurrentRe t₀ t' τ c) puncturedPlane ∧ ContDiffOn ℝ ∞ (warpedCurrentIm t₀ t' τ c) puncturedPlane ∧
    ContDiffOn ℝ ∞ (relativeCurrentRe t₀ t' τ c) puncturedPlane ∧ ContinuousOn (relativeCurrentDiv t₀ t' τ c) puncturedPlane ∧
    ContinuousOn (defectVolumeDensity t₀ t' τ c) puncturedPlane ∧ ∀ z ∈ puncturedPlane,
      defectVolumeDensity t₀ t' τ c z = equationNormSqDensity t₀ t' τ c z + excessDensity τ z - relativeCurrentDiv t₀ t' τ c z := by
  obtain ⟨hsm, -, -, -, -⟩ := warpedMetric_isSmoothPositiveOn_and_eq_cosh h.param_mem_Icc
  obtain ⟨hX, hH, hD, hid⟩ := (Fact.out : PointwiseSumOfSquaresIdentity) (warpedMetric τ) puncturedPlane hsm t₀ t' c (by linarith [h.one_le_firstCoupling])
    (by linarith [h.two_lt_secondCoupling]) h.contDiffOn
  have hY : ContDiffOn ℝ ∞ (relativeCurrentRe t₀ t' τ c) puncturedPlane := hX.sub contDiff_seedCurrentRe.contDiffOn
  have hvol : ContinuousOn (warpedMetric τ).volumeDensity puncturedPlane := by
    have := ((hsm.contDiffOn_logConformalFactor.continuousOn.const_smul (2 : ℝ)).rexp).mul (hsm.contDiffOn_firstFiberWarp.continuousOn.mul hsm.contDiffOn_secondFiberWarp.continuousOn)
    exact this.congr fun z _ => by simp [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, smul_eq_mul]
  refine ⟨hX, hH, hY, ((continuousOn_derivAlong_of_contDiffOn hY).1.add (continuousOn_derivAlong_of_contDiffOn hH).2), hD.continuousOn.mul hvol, fun z hz => ?_⟩
  have e := hid z hz
  have hdt : derivAlongReal (relativeCurrentRe t₀ t' τ c) z = derivAlongReal (warpedCurrentRe t₀ t' τ c) z - 3 * coshWeight z := by
    rw [show relativeCurrentRe t₀ t' τ c = fun y => warpedCurrentRe t₀ t' τ c y - seedCurrentRe y from rfl,
      (derivAlong_sub (f := warpedCurrentRe t₀ t' τ c) (g := seedCurrentRe) (differentiableAt_of_contDiffOn_puncturedPlane hX hz) (contDiff_seedCurrentRe.differentiable (by simp) z)).1, derivAlongReal_seedCurrentRe]
  simp only [defectVolumeDensity, equationNormSqDensity, excessDensity, relativeCurrentDiv, hdt]
  simp only [warpedCurrentRe, warpedCurrentIm] at *
  linarith

end LogarithmicCutoffEstimates
end MonopoleEquations
