import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CircleOperatorCoercivity
open WeightedPuncturedPlane

theorem lengthScale_eq_norm_of_norm_le_half (hG : ScaleFunctionsProperties) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2) : lengthScale z = ‖z‖ :=
  ((hG.2.2.2.1 z hz0).2.2 hz).1

theorem slowWeight_le_two_sub_log_norm (hG : ScaleFunctionsProperties) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2) : slowWeight z ≤ 2 - Real.log ‖z‖ :=
  ((hG.2.2.2.1 z hz0).2.2 hz).2.2

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := compl_mem_ae_iff.2 (measure_singleton 0)

theorem aestronglyMeasurable_of_continuousOn_puncturedPlane {E : Type} [NormedAddCommGroup E] {g : ℂ → E} (hg : ContinuousOn g originComplement) :
    AEStronglyMeasurable g volume := by
  have := hg.aestronglyMeasurable (μ := volume) isOpen_puncturedPlane.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_puncturedPlane] at this

theorem div_lengthScale_sq_eq_div_norm_sq (hG : ScaleFunctionsProperties) {q : ℂ → ℝ} (h0 : q 0 = 0) (hv : ∀ z, 1 / 2 < ‖z‖ → q z = 0) (z : ℂ) :
    q z / lengthScale z ^ 2 = q z / ‖z‖ ^ 2 := by
  by_cases hz : z = 0
  · subst hz; simp [h0]
  by_cases hn : ‖z‖ ≤ 1 / 2
  · rw [lengthScale_eq_norm_of_norm_le_half hG hz hn]
  · rw [hv z (by linarith)]; simp

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem weightedNormIntegrand_zero_zero (h : ℂ → A) (z : ℂ) : weightedNormIntegrand 0 0 h z = ‖h z‖ ^ 2 / lengthScale z ^ 2 := by
  simp [weightedNormIntegrand, scaledJetNormSq]

theorem fderiv_eq_zero_of_half_lt_norm {h : ℂ → A} (hv : ∀ z, 1 / 2 < ‖z‖ → h z = 0) {z : ℂ} (hz : 1 / 2 < ‖z‖) :
    fderiv ℝ h z = 0 := by
  have : h =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw using hv w hw
  rw [this.fderiv_eq]; simp

theorem fderiv_apply_mul_self_vanishing {h : ℂ → A} (hv : ∀ z, 1 / 2 < ‖z‖ → h z = 0) (a : ℂ) :
    (fun z => fderiv ℝ h z (a * z)) 0 = 0 ∧ ∀ z, 1 / 2 < ‖z‖ → fderiv ℝ h z (a * z) = 0 :=
  ⟨by simp, fun z hz => by rw [fderiv_eq_zero_of_half_lt_norm hv hz]; rfl⟩

theorem isScaledDerivBounded_congr (hT : ScaledDerivBoundedCalculus) {p : ℝ} {f g : ℂ → A} (hf : IsScaledDerivBounded p f) (h : ∀ z, f z = g z) : IsScaledDerivBounded p g :=
  (hT A A A).2.2.1 p f g hf fun z _ => h z

theorem isRapidlyDecaying_continuousLinearMap_comp (hT : ScaledDerivBoundedCalculus) {A' : Type} [NormedAddCommGroup A'] [NormedSpace ℝ A']
    (L : A →L[ℝ] A') {f : ℂ → A} (hf : IsRapidlyDecaying f) : IsRapidlyDecaying fun z => L (f z) :=
  fun p => (hT A A' A').2.2.2.2.1 L p f (hf p)

theorem isRapidlyDecaying_add {f g : ℂ → A} (hf : IsRapidlyDecaying f) (hg : IsRapidlyDecaying g) : IsRapidlyDecaying fun z => f z + g z :=
  fun p => (hf p).add (hg p)

theorem isRapidlyDecaying_fderiv_apply_mul (hT : ScaledDerivBoundedCalculus) (hG : ScaleFunctionsProperties) {h : ℂ → A} (hh : IsRapidlyDecaying h)
    (hv : ∀ z, 1 / 2 < ‖z‖ → h z = 0) (a : ℂ) : IsRapidlyDecaying (fun z => fderiv ℝ h z (a * z)) := by
  intro p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hre, him⟩ := id hG
  have hsm : ContDiffOn ℝ ∞ (fun z => fderiv ℝ h z (a * z)) originComplement := by
    have h1 := (hh p).contDiffOn.fderiv_of_isOpen (m := ∞) isOpen_puncturedPlane (by simp)
    exact h1.clm_apply (contDiffOn_const.mul contDiffOn_id)
  set D : ℂ → ℂ →L[ℝ] A := fun z => lengthScale z • fderiv ℝ h z with hD
  have hDt : IsScaledDerivBounded p D := ((hT A A A).2.2.2.1 p h (hh p)).2.2.1
  have hap : ∀ b : ℂ, IsScaledDerivBounded p fun z => D z b := fun b =>
    (hT (ℂ →L[ℝ] A) A A).2.2.2.2.1 (ContinuousLinearMap.apply ℝ A b) p D hDt
  have hsm1 : ∀ (c : ℂ → ℝ) (b : ℂ), IsScaledDerivBounded 0 c → IsScaledDerivBounded p fun z => c z • D z b := fun c b hc => by
    have := (hT ℝ A A).2.2.2.2.2.1 (ContinuousLinearMap.lsmul ℝ ℝ) 0 p c _ hc (hap b)
    rw [zero_add] at this
    exact isScaledDerivBounded_congr hT this fun z => by simp
  have hg : IsScaledDerivBounded p ((fun z => (z.re / ‖z‖) • D z a) + fun z => (z.im / ‖z‖) • D z (a * Complex.I)) :=
    (hsm1 _ a hre).add (hsm1 _ _ him)
  refine (hT A A A).2.2.2.2.2.2.2.2.2.1 _ p {z | ‖z‖ < 1 / 2} {z | 1 / 2 < ‖z‖} _ 0 hsm
    (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_const continuous_norm)
    ⟨3, fun z hz hR => ?_⟩ (fun z hz => ?_) (fun z hz => ?_) hg (IsScaledDerivBounded.zero p)
  · rcases lt_trichotomy ‖z‖ (1 / 2) with h1 | h1 | h1
    · exact Or.inl h1
    · exfalso
      have := slowWeight_le_two_sub_log_norm hG hz h1.le
      rw [h1, one_div, Real.log_inv] at this
      linarith [Real.log_two_lt_d9]
    · exact Or.inr h1
  · by_cases hz0 : z = 0
    · subst hz0; simp
    have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
    simp only [Pi.add_apply, hD, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_smul]
    rw [lengthScale_eq_norm_of_norm_le_half hG hz0 (le_of_lt hz), div_mul_cancel₀ _ hz', div_mul_cancel₀ _ hz', ← map_smul,
      ← map_smul, ← map_add]
    congr 1
    rw [Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im z]
    ring
  · simp [fderiv_eq_zero_of_half_lt_norm hv hz]
end

theorem isRapidlyDecaying_inner (hT : ScaledDerivBoundedCalculus) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {a b : ℂ → W} (ha : IsRapidlyDecaying a) (hb : IsRapidlyDecaying b) : IsRapidlyDecaying fun z => ⟪a z, b z⟫ := fun p => by
  have := (hT W W ℝ).2.2.2.2.2.1 (innerSL ℝ) p 0 a b (ha p) (hb 0)
  rw [add_zero] at this
  exact isScaledDerivBounded_congr hT this fun z => innerSL_apply_apply ℝ _ _

theorem integrable_div_lengthScale_sq (hT : ScaledDerivBoundedCalculus) (hG : ScaleFunctionsProperties) {q : ℂ → ℝ} (hq : IsRapidlyDecaying q) :
    Integrable fun z => q z / lengthScale z ^ 2 := by
  obtain ⟨C, hC⟩ := ((hT ℝ ℝ ℝ).2.2.2.1 (-4) q (hq (-4))).2.1
  have hint : Integrable fun z => slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2 := hG.2.2.2.2.2.2.2.2.2.2.1
  have hell : IsWeight lengthScale := hG.2.2.2.2.2.1
  refine (hint.const_mul C).mono' (aestronglyMeasurable_of_continuousOn_puncturedPlane ?_) ?_
  · exact (hq 0).contDiffOn.continuousOn.div (hell.contDiffOn.continuousOn.pow 2)
      fun z hz => pow_ne_zero _ (hell.pos z hz).ne'
  · filter_upwards [ae_mem_puncturedPlane] with z hz
    rw [norm_div, Real.norm_eq_abs (lengthScale z ^ 2), abs_of_nonneg (by positivity), mul_div_assoc']
    exact div_le_div_of_nonneg_right (hC z hz) (by positivity)

theorem integrable_div_norm_sq (hT : ScaledDerivBoundedCalculus) (hG : ScaleFunctionsProperties) {q : ℂ → ℝ} (hq : IsRapidlyDecaying q) (h0 : q 0 = 0)
    (hv : ∀ z, 1 / 2 < ‖z‖ → q z = 0) : Integrable fun z => q z / ‖z‖ ^ 2 := by
  have := integrable_div_lengthScale_sq hT hG hq
  simp_rw [div_lengthScale_sq_eq_div_norm_sq hG h0 hv] at this
  exact this
end CircleOperatorCoercivity
end MonopoleEquations
