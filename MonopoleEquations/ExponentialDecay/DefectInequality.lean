import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace SeedCutoffDefect

def scaledCutoff (n : ℝ) (z : ℂ) : ℝ := radialCutoff ((2 * n)⁻¹ • z)

def cutoffToSeed (n : ℝ) (c : ℂ → FieldSpace) : ℂ → FieldSpace := fun x => hyperbolicProductSeed x + scaledCutoff n x • (c x - hyperbolicProductSeed x)

lemma measurableSet_puncturedPlane : MeasurableSet puncturedPlane := (measurableSet_singleton (0 : ℂ)).compl

lemma radialCutoff_spec (hM : InterpolatedMetricFamilyProperties) (z : ℂ) :
    0 ≤ radialCutoff z ∧ radialCutoff z ≤ 1 ∧ (‖z‖ ≤ 1 / 2 → radialCutoff z = 1) ∧ (1 ≤ ‖z‖ → radialCutoff z = 0) :=
  ⟨(hM.2.1 z).1, (hM.2.1 z).2.1, (hM.2.1 z).2.2.1, (hM.2.1 z).2.2.2.1⟩

lemma norm_inv_two_mul_smul {n : ℝ} (hn : 0 < n) (z : ℂ) : ‖(2 * n)⁻¹ • z‖ = ‖z‖ / (2 * n) := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith : (0 : ℝ) < 2 * n)]
  field_simp

lemma scaledCutoff_eq_one_of_norm_le (hM : InterpolatedMetricFamilyProperties) {n : ℝ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ ≤ n) : scaledCutoff n z = 1 := by
  apply (radialCutoff_spec hM _).2.2.1
  rw [norm_inv_two_mul_smul hn, div_le_iff₀ (by linarith)]; linarith

lemma scaledCutoff_eq_zero_of_le_norm (hM : InterpolatedMetricFamilyProperties) {n : ℝ} (hn : 0 < n) {z : ℂ} (hz : 2 * n ≤ ‖z‖) : scaledCutoff n z = 0 := by
  apply (radialCutoff_spec hM _).2.2.2
  rw [norm_inv_two_mul_smul hn, le_div_iff₀ (by linarith)]; linarith

lemma scaledCutoff_mem_Icc (hM : InterpolatedMetricFamilyProperties) (n : ℝ) (z : ℂ) : 0 ≤ scaledCutoff n z ∧ scaledCutoff n z ≤ 1 :=
  ⟨(radialCutoff_spec hM _).1, (radialCutoff_spec hM _).2.1⟩

lemma contDiff_scaledCutoff (hM : InterpolatedMetricFamilyProperties) (n : ℝ) : ContDiff ℝ ∞ (scaledCutoff n) :=
  hM.1.comp (contDiff_const_smul _)

lemma exists_abs_deriv_scaledCutoff_le (hM : InterpolatedMetricFamilyProperties) : ∃ B, 0 ≤ B ∧ ∀ n : ℝ, 1 ≤ n → ∀ z, |derivAlongReal (scaledCutoff n) z| + |derivAlongImag (scaledCutoff n) z| ≤ B := by
  have hc : Continuous (fderiv ℝ radialCutoff) := hM.1.continuous_fderiv (by simp)
  have hs : HasCompactSupport radialCutoff := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1)
    intro z hz
    apply (radialCutoff_spec hM z).2.2.2
    simp only [mem_closedBall, dist_zero_right, not_le] at hz
    exact hz.le
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (hs.fderiv ℝ)
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  refine ⟨2 * C, by positivity, fun n hn z => ?_⟩
  set a : ℝ := (2 * n)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha]; apply inv_le_one_of_one_le₀; linarith
  have hd : HasFDerivAt (scaledCutoff n) ((fderiv ℝ radialCutoff (a • z)).comp (a • ContinuousLinearMap.id ℝ ℂ)) z :=
    (hM.1.differentiable (by simp) _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul a)
  have key : ∀ v : ℂ, ‖v‖ = 1 → |fderiv ℝ (scaledCutoff n) z v| ≤ C := by
    intro v hv
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    calc |fderiv ℝ radialCutoff (a • z) (a • v)| ≤ ‖fderiv ℝ radialCutoff (a • z)‖ * ‖a • v‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * 1 := by
          apply mul_le_mul (hC _) _ (norm_nonneg _) hC0
          rw [norm_smul, hv, Real.norm_of_nonneg ha0.le, mul_one]; exact ha1
      _ = C := mul_one C
  have k1 := key 1 (by simp)
  have k2 := key Complex.I (by simp)
  simp only [derivAlongReal, derivAlongImag]
  linarith

lemma cutoffToSeed_eventuallyEq_of_norm_lt (hM : InterpolatedMetricFamilyProperties) {n : ℝ} (hn : 0 < n) (c : ℂ → FieldSpace) {z : ℂ} (hz : ‖z‖ < n) :
    cutoffToSeed n c =ᶠ[𝓝 z] c := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with x hx
  simp [cutoffToSeed, scaledCutoff_eq_one_of_norm_le hM hn (le_of_lt hx)]

lemma cutoffToSeed_eq_hyperbolicProductSeed_of_le_norm (hM : InterpolatedMetricFamilyProperties) {n : ℝ} (hn : 0 < n) (c : ℂ → FieldSpace) {z : ℂ} (hz : 2 * n ≤ ‖z‖) :
    cutoffToSeed n c z = hyperbolicProductSeed z := by
  simp [cutoffToSeed, scaledCutoff_eq_zero_of_le_norm hM hn hz]

lemma contDiffOn_cutoffToSeed (hM : InterpolatedMetricFamilyProperties) (hS : SeedReferenceProperties) (n : ℝ) (c : ℂ → FieldSpace) (hc : ContDiffOn ℝ ∞ c puncturedPlane) :
    ContDiffOn ℝ ∞ (cutoffToSeed n c) puncturedPlane :=
  hS.1.contDiffOn.add ((contDiff_scaledCutoff hM n).contDiffOn.smul (hc.sub hS.1.contDiffOn))

lemma fieldEquations_defectDensity_congr_of_eventuallyEq (hS : SeedReferenceProperties) (m : WarpedMetric) {c c' : ℂ → FieldSpace} {z : ℂ} (h : c =ᶠ[𝓝 z] c') :
    (∀ t, fieldEquations t m c z = fieldEquations t m c' z) ∧ ∀ t₀ t', planarDefectDensity t₀ t' m c z = planarDefectDensity t₀ t' m c' z := by
  have := hS.2.2.2.2.2.2 m m c c' z (h.mono fun x hx => ⟨rfl, rfl, rfl, hx⟩)
  exact ⟨fun t => (this.1 t).1, this.2.1⟩

lemma fieldEquations_warpedMetric_eq_of_one_lt_norm (hS : SeedReferenceProperties) (hM : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (c : ℂ → FieldSpace) {z : ℂ}
    (hz : 1 < ‖z‖) : ∀ t, fieldEquations t (warpedMetric τ) c z = fieldEquations t hyperbolicPlaneProductMetric c z := by
  have hA := (hM.2.2.2.2.2.1 τ hτ).2.2.2.2
  have := hS.2.2.2.2.2.2 (warpedMetric τ) hyperbolicPlaneProductMetric c c z ?_
  · exact fun t => (this.1 t).1
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with x hx
  obtain ⟨h1, h2, h3⟩ := (hA x).1 (le_of_lt hx)
  exact ⟨by simp [hyperbolicPlaneProductMetric, h1], by simp [hyperbolicPlaneProductMetric, h2], by simp [hyperbolicPlaneProductMetric, h3], rfl⟩

lemma volumeDensity_warpedMetric_nonneg (hM : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : 0 ≤ (warpedMetric τ).volumeDensity z := by
  obtain ⟨-, -, -, -, hP, hQ, -⟩ := (hM.2.2.2.2.2.1 τ hτ).2.2.2.2 z
  have : 0 ≤ (warpedMetric τ).firstFiberWarp z := by linarith
  have : 0 ≤ (warpedMetric τ).secondFiberWarp z := by linarith
  unfold WarpedMetric.volumeDensity WarpedMetric.fiberWarpProduct; positivity

lemma volumeDensity_warpedMetric_eq_coshWeight (hM : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    (warpedMetric τ).volumeDensity z = coshWeight z := by
  obtain ⟨h1, h2, h3⟩ := ((hM.2.2.2.2.2.1 τ hτ).2.2.2.2 z).1 hz
  simp [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, coshWeight, h1, h2, h3]

lemma adjointCovDerivAngular_congr_of_eventuallyEq (m : WarpedMetric) {c c' : ℂ → FieldSpace} {z : ℂ} (h : c =ᶠ[𝓝 z] c') :
    adjointCovDerivAngular m c (secondFiberPotential c) z = adjointCovDerivAngular m c' (secondFiberPotential c') z := by
  have h3 : secondFiberPotential c =ᶠ[𝓝 z] secondFiberPotential c' := h.mono fun x hx => by simp [secondFiberPotential, hx]
  have h0 : c z = c' z := h.eq_of_nhds
  unfold adjointCovDerivAngular adjointCovDerivIm adjointCovDerivRe derivAlongImag derivAlongReal
  rw [h3.fderiv_eq]
  simp only [potentialIm, potentialRe, secondFiberPotential, h0]

lemma equationWeightedNormSq_zero (t : GaugeFactor 2 2 → ℝ) : equationWeightedNormSq t 0 = 0 := by simp [equationWeightedNormSq, couplingWeightedNormSq]
lemma zero_eval (v : MatterSpace) : (0 : BoundedPolynomialMap).eval v = 0 := by simp [BoundedPolynomialMap.eval]
lemma coshWeight_nonneg (z : ℂ) : 0 ≤ coshWeight z := by unfold coshWeight; positivity

lemma integrableOn_equationWeightedNormSq_mul_volumeDensity (hM : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) {e : ℂ → BoundedPolynomialMap}
    (he : ∀ z, ‖z‖ ≤ R₁ ∨ R₂ ≤ ‖z‖ → e z = 0) (hec : Continuous e) {c : ℂ → FieldSpace} (hc : ContinuousOn c puncturedPlane)
    (t : GaugeFactor 2 2 → ℝ) : IntegrableOn (fun z => equationWeightedNormSq t ((e z).eval (spinorField c z)) * (warpedMetric τ).volumeDensity z) puncturedPlane := by
  let K : Set ℂ := {z | R₁ ≤ ‖z‖} ∩ closedBall 0 R₂
  have hK : IsCompact K := (isCompact_closedBall 0 R₂).inter_left (isClosed_le continuous_const continuous_norm)
  have hKO : K ⊆ puncturedPlane := fun z hz hz0 => by
    have : R₁ ≤ ‖z‖ := hz.1
    rw [Set.mem_singleton_iff.1 hz0, norm_zero] at this; linarith
  have hsm := (hM.2.2.2.2.2.1 τ hτ).1
  have hσ := hsm.contDiffOn_logConformalFactor.continuousOn
  have hP := hsm.contDiffOn_firstFiberWarp.continuousOn
  have hQ := hsm.contDiffOn_secondFiberWarp.continuousOn
  have hvol : ContinuousOn (warpedMetric τ).volumeDensity puncturedPlane := by unfold WarpedMetric.volumeDensity WarpedMetric.fiberWarpProduct; fun_prop
  have hph : ContinuousOn (spinorField c) puncturedPlane := by unfold spinorField; fun_prop
  have hQc : Continuous (equationWeightedNormSq t) := by unfold equationWeightedNormSq couplingWeightedNormSq; fun_prop
  have hev : Continuous fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2 := by unfold BoundedPolynomialMap.eval; fun_prop
  have h1 : ContinuousOn (fun z => (e z, spinorField c z)) puncturedPlane := hec.continuousOn.prodMk hph
  have hcont : ContinuousOn (fun z => equationWeightedNormSq t ((e z).eval (spinorField c z)) * (warpedMetric τ).volumeDensity z) puncturedPlane :=
    (hQc.comp_continuousOn (hev.comp_continuousOn h1)).mul hvol
  refine ((hcont.mono hKO).integrableOn_compact hK).of_forall_sdiff_eq_zero measurableSet_puncturedPlane (fun z hz => ?_)
  have hz' : ‖z‖ ≤ R₁ ∨ R₂ ≤ ‖z‖ := by
    by_contra hn
    push_neg at hn
    exact hz.2 ⟨hn.1.le, by simpa using hn.2.le⟩
  simp [he z hz', zero_eval, equationWeightedNormSq_zero]

lemma integrableOn_coshWeight_mul_norm_sub_seed_sq (hS : SeedReferenceProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {c : ℂ → FieldSpace}
    (hW : WeightedConfiguration τ y c) : IntegrableOn (fun z => coshWeight z * ‖c z - hyperbolicProductSeed z‖ ^ 2) {z : ℂ | 1 ≤ ‖z‖} := by
  obtain ⟨C, hC⟩ := (hW : WeightedVariation τ (c - referenceConfiguration τ y)).exists_weightedBounds 0
  have h := hC.bound_away_from_origin.1
  have hsub : {z : ℂ | 1 ≤ ‖z‖} ⊆ {z : ℂ | 1 / 2 ≤ ‖z‖} := fun z hz => by
    simp only [Set.mem_setOf_eq] at *; linarith
  refine (h.mono_set hsub).congr_fun (fun z hz => ?_) (measurableSet_le measurable_const measurable_norm)
  have hcr := (hS.2.2.2.2.2.1 τ hτ y).2.1 z hz
  simp [iteratedFDerivNorm, norm_iteratedFDeriv_zero, hcr]

lemma tendsto_integral_le_norm_atTop_zero {g : ℂ → ℝ} (hg : IntegrableOn g {z : ℂ | 1 ≤ ‖z‖}) :
    Tendsto (fun ρ : ℝ => ∫ z in {z : ℂ | ρ ≤ ‖z‖}, g z) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := g) (s := fun ρ : ℝ => {z : ℂ | ρ ≤ ‖z‖})
    (fun ρ => measurableSet_le measurable_const measurable_norm)
    (fun a b hab z hz => le_trans hab hz) ⟨1, hg⟩
  have he : (⋂ ρ : ℝ, {z : ℂ | ρ ≤ ‖z‖}) = ∅ := by
    ext z
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨‖z‖ + 1, by linarith⟩
  rwa [he, Measure.restrict_empty, integral_zero_measure] at h

lemma exists_norm_sub_le_one_of_tendsto_cocompact (f : ℂ → FieldSpace) (g : ℂ → FieldSpace) (h : Tendsto (fun z => f z - g z) (cocompact ℂ) (𝓝 0)) :
    ∃ R, ∀ z : ℂ, R ≤ ‖z‖ → ‖f z - g z‖ ≤ 1 := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop] at h
  have := h.eventually (Metric.closedBall_mem_nhds (0 : FieldSpace) one_pos)
  rw [Filter.eventually_comap, Filter.eventually_atTop] at this
  obtain ⟨R, hR⟩ := this
  exact ⟨R, fun z hz => by simpa using hR _ hz z rfl⟩

lemma integral_defectVolumeDensity_ball_le (hDC : DefectIdentityForSeedAsymptotic) (hQ : CutoffSeedEquationEstimate) (hT : GaugeInvariantBoundsNearPuncture) (hG : WeightedGaugeGroupAction) (hS : SeedReferenceProperties) (hM : InterpolatedMetricFamilyProperties)
    {t₀ t' : ℝ} (h1 : 1 ≤ t₀) (h2 : 2 < t') {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} (hR : 2 ≤ R₁)
    (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) {τ : ℝ} {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} (hg : AdmissibleExponentsAt τ y)
    (hW : WeightedSolution t₀ t' τ y e c) : ∃ K N : ℝ, 0 ≤ K ∧ ∀ ρ : ℝ, N ≤ ρ →
      IntegrableOn (defectVolumeDensity t₀ t' τ c) (ball 0 ρ ∩ puncturedPlane) ∧
      ∫ z in ball 0 ρ ∩ puncturedPlane, defectVolumeDensity t₀ t' τ c z ≤
        (∫ z in puncturedPlane, equationWeightedNormSq (doubletCouplings t₀ t') ((e z).eval (spinorField c z)) * (warpedMetric τ).volumeDensity z) + (∫ z in puncturedPlane, excessDensity τ z) +
          K * ∫ z in {z : ℂ | ρ ≤ ‖z‖}, coshWeight z * ‖c z - hyperbolicProductSeed z‖ ^ 2 := by
  have hτ := hg.mem_unitInterval
  obtain ⟨CQ, hCQ, hQd, hdfc, hcut⟩ := hQ t₀ t' h1 h2
  obtain ⟨hcs, -, -, htend, -⟩ := (hG τ hτ y).2.2.2.2.2.2.2.1 c hW.weightedConfiguration
  obtain ⟨R₃, hR₃⟩ := exists_norm_sub_le_one_of_tendsto_cocompact c hyperbolicProductSeed htend
  obtain ⟨B, hB0, hB⟩ := exists_abs_deriv_scaledCutoff_le hM
  have hsol : ∀ z ∈ puncturedPlane, fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c z = (e z).eval (spinorField c z) :=
    fun z hz => sub_eq_zero.1 (hW.perturbedEquations_eq_zero z hz)
  have hez : ∀ z : ℂ, ‖z‖ ≤ R₁ ∨ R₂ ≤ ‖z‖ → e z = 0 := he.eq_zero_of_norm_le_or_ge
  have hin : ∀ z ∈ puncturedPlane, ‖z‖ < 2 → fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c z = 0 := fun z hz h => by
    rw [hsol z hz, hez z (Or.inl (by linarith)), zero_eval]
  obtain ⟨CT, hCT⟩ := hT t₀ t' h1 h2 τ y c hg hW.weightedConfiguration hin
  refine ⟨CQ ^ 3 * (B + 1) ^ 2, max (max R₂ R₃) 2, by positivity, fun ρ hρ => ?_⟩
  have hρ2 : 2 ≤ ρ := le_trans (le_max_right _ _) hρ
  have hρR₂ : R₂ ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hρ
  have hρR₃ : R₃ ≤ ρ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hρ
  have hρ0 : 0 < ρ := by linarith
  have hnear : ∀ z : ℂ, ‖z‖ < ρ → cutoffToSeed ρ c =ᶠ[𝓝 z] c := fun z hz => cutoffToSeed_eventuallyEq_of_norm_lt hM hρ0 c hz
  have hpt : ∀ z : ℂ, ‖z‖ < ρ → cutoffToSeed ρ c z = c z := fun z hz => (hnear z hz).eq_of_nhds
  obtain ⟨hint, heq⟩ := hDC t₀ t' h1 h2 τ hτ (cutoffToSeed ρ c) (2 * ρ) CT (by linarith)
    (contDiffOn_cutoffToSeed hM hS ρ c hcs) (fun z hz => cutoffToSeed_eq_hyperbolicProductSeed_of_le_norm hM hρ0 c hz)
    (fun z hz h => by rw [(fieldEquations_defectDensity_congr_of_eventuallyEq hS _ (hnear z (by linarith))).1]; exact hin z hz h)
    (fun z hz h => by
      have hz' : ‖z‖ < ρ := by linarith
      have e1 : spinorField (cutoffToSeed ρ c) z = spinorField c z := by simp only [spinorField, hpt z hz']
      have e2 : firstFiberPotential (cutoffToSeed ρ c) z = firstFiberPotential c z := by simp only [firstFiberPotential, hpt z hz']
      have e3 : secondFiberPotential (cutoffToSeed ρ c) z = secondFiberPotential c z := by simp only [secondFiberPotential, hpt z hz']
      rw [e1, e2, e3, adjointCovDerivAngular_congr_of_eventuallyEq _ (hnear z hz')]
      exact hCT z hz h)
  have hdfv : ∀ z ∈ ball (0 : ℂ) ρ ∩ puncturedPlane, defectVolumeDensity t₀ t' τ c z = defectVolumeDensity t₀ t' τ (cutoffToSeed ρ c) z := fun z hz => by
    have : ‖z‖ < ρ := by simpa using hz.1
    simp only [defectVolumeDensity, (fieldEquations_defectDensity_congr_of_eventuallyEq hS (warpedMetric τ) (hnear z this)).2 t₀ t']
  have hmeas : MeasurableSet (ball (0 : ℂ) ρ ∩ puncturedPlane) := measurableSet_ball.inter measurableSet_puncturedPlane
  have hint' : IntegrableOn (defectVolumeDensity t₀ t' τ c) (ball 0 ρ ∩ puncturedPlane) :=
    (hint.mono_set Set.inter_subset_right).congr_fun (fun z hz => (hdfv z hz).symm) hmeas
  refine ⟨hint', ?_⟩
  have hnn : ∀ z, 0 ≤ defectVolumeDensity t₀ t' τ (cutoffToSeed ρ c) z := fun z => mul_nonneg (hdfc _ _ _) (volumeDensity_warpedMetric_nonneg hM hτ z)
  set K := CQ ^ 3 * (B + 1) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set g : ℂ → ℝ := fun z => coshWeight z * ‖c z - hyperbolicProductSeed z‖ ^ 2 with hgdef
  set S : Set ℂ := {z : ℂ | ρ ≤ ‖z‖} with hSdef
  have hmeasS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hgnn : ∀ z, 0 ≤ g z := fun z => mul_nonneg (coshWeight_nonneg z) (by positivity)
  have hgi : IntegrableOn g S := (integrableOn_coshWeight_mul_norm_sub_seed_sq hS hτ hW.weightedConfiguration).mono_set (fun z hz => by
    simp only [hSdef, Set.mem_setOf_eq] at *; linarith)
  have hgS : Integrable (S.indicator g) := hgi.integrable_indicator hmeasS
  have hpi := integrableOn_equationWeightedNormSq_mul_volumeDensity hM hτ (by linarith : (0 : ℝ) < R₁) hez he.contDiff.continuous hcs.continuousOn (doubletCouplings t₀ t')
  have hpnn : ∀ z, 0 ≤ equationWeightedNormSq (doubletCouplings t₀ t') ((e z).eval (spinorField c z)) * (warpedMetric τ).volumeDensity z :=
    fun z => mul_nonneg (hQd _).1 (volumeDensity_warpedMetric_nonneg hM hτ z)
  have hpw : ∀ z ∈ puncturedPlane, equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) (cutoffToSeed ρ c) z) * (warpedMetric τ).volumeDensity z ≤
      equationWeightedNormSq (doubletCouplings t₀ t') ((e z).eval (spinorField c z)) * (warpedMetric τ).volumeDensity z + K * S.indicator g z := by
    intro z hz
    by_cases hzr : ‖z‖ < ρ
    · have hind : 0 ≤ K * S.indicator g z := mul_nonneg hK0 (Set.indicator_nonneg (fun x _ => hgnn x) z)
      rw [((fieldEquations_defectDensity_congr_of_eventuallyEq hS _ (hnear z hzr)).1 _).trans (hsol z hz)]
      linarith
    · have hzS : z ∈ S := le_of_not_gt hzr
      rw [Set.indicator_of_mem hzS]
      have h1z : 1 < ‖z‖ := by linarith
      rw [volumeDensity_warpedMetric_eq_coshWeight hM hτ h1z.le, fieldEquations_warpedMetric_eq_of_one_lt_norm hS hM hτ (cutoffToSeed ρ c) h1z]
      have hc0 : fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c z = 0 := by
        rw [← fieldEquations_warpedMetric_eq_of_one_lt_norm hS hM hτ c h1z, hsol z hz, hez z (Or.inr (by linarith)), zero_eval]
      have hdc : DifferentiableAt ℝ c z :=
        (hcs.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hz)
      have hcu := hcut c (scaledCutoff ρ) z hdc ((contDiff_scaledCutoff hM ρ).differentiable (by simp) z)
      rw [hc0, smul_zero, sub_zero] at hcu
      have hu : ‖c z - hyperbolicProductSeed z‖ ≤ 1 := hR₃ z (by linarith)
      have hu0 : 0 ≤ ‖c z - hyperbolicProductSeed z‖ := norm_nonneg _
      have hd := hB ρ (by linarith) z
      obtain ⟨h0, h1⟩ := scaledCutoff_mem_Icc hM ρ z
      have hsq : |scaledCutoff ρ z ^ 2 - scaledCutoff ρ z| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
      have hE : ‖fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (cutoffToSeed ρ c) z‖ ≤ CQ * (B + 1) * ‖c z - hyperbolicProductSeed z‖ := by
        calc ‖fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (cutoffToSeed ρ c) z‖
            ≤ CQ * ((|derivAlongReal (scaledCutoff ρ) z| + |derivAlongImag (scaledCutoff ρ) z|) * ‖c z - hyperbolicProductSeed z‖ +
                |scaledCutoff ρ z ^ 2 - scaledCutoff ρ z| * ‖c z - hyperbolicProductSeed z‖ ^ 2) := hcu
          _ ≤ CQ * (B * ‖c z - hyperbolicProductSeed z‖ + 1 * ‖c z - hyperbolicProductSeed z‖) := by
              gcongr
              calc ‖c z - hyperbolicProductSeed z‖ ^ 2 = ‖c z - hyperbolicProductSeed z‖ * ‖c z - hyperbolicProductSeed z‖ := sq _
                _ ≤ 1 * ‖c z - hyperbolicProductSeed z‖ := by gcongr
                _ = ‖c z - hyperbolicProductSeed z‖ := one_mul _
          _ = CQ * (B + 1) * ‖c z - hyperbolicProductSeed z‖ := by ring
      have hE0 : 0 ≤ ‖fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (cutoffToSeed ρ c) z‖ := norm_nonneg _
      have hw := coshWeight_nonneg z
      have hp' : 0 ≤ equationWeightedNormSq (doubletCouplings t₀ t') ((e z).eval (spinorField c z)) * coshWeight z := mul_nonneg (hQd _).1 hw
      calc equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (cutoffToSeed ρ c) z) * coshWeight z
          ≤ CQ * ‖fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (cutoffToSeed ρ c) z‖ ^ 2 * coshWeight z :=
            mul_le_mul_of_nonneg_right (hQd _).2 (coshWeight_nonneg z)
        _ ≤ CQ * (CQ * (B + 1) * ‖c z - hyperbolicProductSeed z‖) ^ 2 * coshWeight z := by gcongr
        _ = K * g z := by rw [hK, hgdef]; ring
        _ ≤ _ := by linarith
  have hq : ∫ z in puncturedPlane, equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) (cutoffToSeed ρ c) z) * (warpedMetric τ).volumeDensity z ≤
      (∫ z in puncturedPlane, equationWeightedNormSq (doubletCouplings t₀ t') ((e z).eval (spinorField c z)) * (warpedMetric τ).volumeDensity z) + K * ∫ z in S, g z := by
    calc _ ≤ ∫ z in puncturedPlane, (equationWeightedNormSq (doubletCouplings t₀ t') ((e z).eval (spinorField c z)) * (warpedMetric τ).volumeDensity z + K * S.indicator g z) :=
          integral_mono_of_nonneg (ae_of_all _ (fun z => mul_nonneg (hQd _).1 (volumeDensity_warpedMetric_nonneg hM hτ z)))
            (hpi.add (hgS.integrableOn.const_mul K)) ((ae_restrict_iff' measurableSet_puncturedPlane).2 (ae_of_all _ (fun z hz => hpw z hz)))
      _ = (∫ z in puncturedPlane, equationWeightedNormSq (doubletCouplings t₀ t') ((e z).eval (spinorField c z)) * (warpedMetric τ).volumeDensity z) +
            K * ∫ z in puncturedPlane, S.indicator g z := by
          rw [integral_add hpi (hgS.integrableOn.const_mul K), integral_const_mul]
      _ ≤ _ := by
          gcongr
          calc ∫ z in puncturedPlane, S.indicator g z ≤ ∫ z, S.indicator g z :=
                setIntegral_le_integral hgS (ae_of_all _ (Set.indicator_nonneg (fun x _ => hgnn x)))
            _ = ∫ z in S, g z := integral_indicator hmeasS
  calc ∫ z in ball 0 ρ ∩ puncturedPlane, defectVolumeDensity t₀ t' τ c z = ∫ z in ball 0 ρ ∩ puncturedPlane, defectVolumeDensity t₀ t' τ (cutoffToSeed ρ c) z :=
        setIntegral_congr_fun hmeas hdfv
    _ ≤ ∫ z in puncturedPlane, defectVolumeDensity t₀ t' τ (cutoffToSeed ρ c) z :=
        setIntegral_mono_set hint (ae_of_all _ hnn) Set.inter_subset_right.eventuallyLE
    _ = _ := heq
    _ ≤ _ := by linarith

end SeedCutoffDefect
open SeedCutoffDefect

theorem defectInequality [Fact DefectIdentityForSeedAsymptotic] [Fact CutoffSeedEquationEstimate] [Fact GaugeInvariantBoundsNearPuncture] [Fact WeightedGaugeGroupAction] [Fact SeedReferenceProperties]
    [Fact InterpolatedMetricFamilyProperties] : DefectInequality := by
  intro t₀ t' h1 h2 R₁ R₂ e hR he τ y c hg hW
  have hM : InterpolatedMetricFamilyProperties := Fact.out
  have hS : SeedReferenceProperties := Fact.out
  obtain ⟨K, N, hK0, hstep⟩ := integral_defectVolumeDensity_ball_le Fact.out Fact.out Fact.out Fact.out hS hM h1 h2 hR he hg hW
  obtain ⟨-, -, -, hdfc, -⟩ := (Fact.out : CutoffSeedEquationEstimate) t₀ t' h1 h2
  set A := (∫ z in puncturedPlane, equationWeightedNormSq (doubletCouplings t₀ t') ((e z).eval (spinorField c z)) * (warpedMetric τ).volumeDensity z) + ∫ z in puncturedPlane, excessDensity τ z with hA
  set T : ℝ → ℝ := fun ρ => ∫ z in {z : ℂ | ρ ≤ ‖z‖}, coshWeight z * ‖c z - hyperbolicProductSeed z‖ ^ 2 with hTdef
  have hT : Tendsto T atTop (𝓝 0) := tendsto_integral_le_norm_atTop_zero (integrableOn_coshWeight_mul_norm_sub_seed_sq hS hg.mem_unitInterval hW.weightedConfiguration)
  set r : ℕ → ℝ := fun n => (n : ℝ) + max N 1 with hr
  have hrt : Tendsto r atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hrN : ∀ n, N ≤ r n := fun n => by
    simp only [hr]; linarith [le_max_left N 1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hcov : AECover (volume.restrict puncturedPlane) atTop (fun n : ℕ => ball (0 : ℂ) (r n)) := aecover_ball hrt
  have hres : ∀ n, (volume.restrict puncturedPlane).restrict (ball (0 : ℂ) (r n)) = volume.restrict (ball 0 (r n) ∩ puncturedPlane) :=
    fun n => Measure.restrict_restrict measurableSet_ball
  have hio : ∀ n, IntegrableOn (defectVolumeDensity t₀ t' τ c) (ball 0 (r n)) (volume.restrict puncturedPlane) := fun n => by
    unfold IntegrableOn; rw [hres]; exact (hstep _ (hrN n)).1
  have hbd : ∀ n, ∫ z in ball 0 (r n), defectVolumeDensity t₀ t' τ c z ∂(volume.restrict puncturedPlane) ≤ A + K * T (r n) :=
    fun n => by rw [hres]; exact (hstep _ (hrN n)).2
  have hnn : ∀ᵐ z ∂(volume.restrict puncturedPlane), 0 ≤ defectVolumeDensity t₀ t' τ c z :=
    ae_of_all _ (fun z => mul_nonneg (hdfc _ _ _) (volumeDensity_warpedMetric_nonneg hM hg.mem_unitInterval z))
  have hKT : Tendsto (fun n => A + K * T (r n)) atTop (𝓝 (A + K * 0)) :=
    tendsto_const_nhds.add ((hT.comp hrt).const_mul K)
  have hev : ∀ᶠ n in atTop, ∫ z in ball 0 (r n), defectVolumeDensity t₀ t' τ c z ∂(volume.restrict puncturedPlane) ≤ A + 1 := by
    have := hKT.eventually (eventually_lt_nhds (by simp : A + K * 0 < A + 1))
    filter_upwards [this] with n hn
    exact (hbd n).trans hn.le
  have hI : Integrable (defectVolumeDensity t₀ t' τ c) (volume.restrict puncturedPlane) :=
    hcov.integrable_of_integral_bounded_of_nonneg_ae (A + 1) hio hnn hev
  refine ⟨hI, ?_⟩
  have hlim := hcov.integral_tendsto_of_countably_generated hI
  have := le_of_tendsto_of_tendsto hlim hKT (Eventually.of_forall hbd)
  simpa using this

instance instFactDefectInequality
    [Fact DefectIdentityForSeedAsymptotic] [Fact CutoffSeedEquationEstimate] [Fact GaugeInvariantBoundsNearPuncture] [Fact WeightedGaugeGroupAction] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] :
    Fact DefectInequality := ⟨defectInequality⟩

end MonopoleEquations
