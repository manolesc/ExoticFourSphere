import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InnerDiskCoercivity
open WeightedPuncturedPlane

def cosArg (z : ℂ) : ℝ := z.re / ‖z‖
def sinArg (z : ℂ) : ℝ := z.im / ‖z‖

theorem cosArg_sq_add_sinArg_sq (z : ℂ) (hz : z ≠ 0) : cosArg z ^ 2 + sinArg z ^ 2 = 1 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  unfold cosArg sinArg
  field_simp
  nlinarith

theorem cosArg_neg (z : ℂ) : cosArg (-z) = -cosArg z := by simp [cosArg, neg_div]
theorem sinArg_neg (z : ℂ) : sinArg (-z) = -sinArg z := by simp [sinArg, neg_div]

theorem hasFDerivAt_norm (z : ℂ) (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem fderiv_norm_apply (z : ℂ) (hz : z ≠ 0) (w : ℂ) :
    fderiv ℝ (fun w : ℂ => ‖w‖) z w = (z.re * w.re + z.im * w.im) / ‖z‖ := by
  rw [(hasFDerivAt_norm z hz).fderiv]
  simp [Complex.inner]
  ring

theorem hasFDerivAt_cosArg (z : ℂ) (hz : z ≠ 0) : HasFDerivAt cosArg
    (z.re • ((-(‖z‖ ^ 2)⁻¹) • (‖z‖⁻¹ • innerSL ℝ z)) + (‖z‖)⁻¹ • Complex.reCLM) z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h := (Complex.reCLM.hasFDerivAt (x := z)).mul ((hasDerivAt_inv hn).comp_hasFDerivAt z (hasFDerivAt_norm z hz))
  have e : cosArg = ⇑Complex.reCLM * (fun y : ℝ => y⁻¹) ∘ norm := by funext w; simp [cosArg, div_eq_mul_inv]
  rw [e]; refine h.congr_fderiv ?_; simp

theorem hasFDerivAt_sinArg (z : ℂ) (hz : z ≠ 0) : HasFDerivAt sinArg
    (z.im • ((-(‖z‖ ^ 2)⁻¹) • (‖z‖⁻¹ • innerSL ℝ z)) + (‖z‖)⁻¹ • Complex.imCLM) z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h := (Complex.imCLM.hasFDerivAt (x := z)).mul ((hasDerivAt_inv hn).comp_hasFDerivAt z (hasFDerivAt_norm z hz))
  have e : sinArg = ⇑Complex.imCLM * (fun y : ℝ => y⁻¹) ∘ norm := by funext w; simp [sinArg, div_eq_mul_inv]
  rw [e]; refine h.congr_fderiv ?_; simp

theorem fderiv_cosArg_apply_self_and_I_mul (z : ℂ) (hz : z ≠ 0) :
    fderiv ℝ cosArg z z = 0 ∧ fderiv ℝ cosArg z (Complex.I * z) = -sinArg z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  rw [(hasFDerivAt_cosArg z hz).fderiv]
  simp [Complex.inner, sinArg]
  constructor
  · field_simp; nlinarith
  · field_simp; ring

theorem fderiv_sinArg_apply_self_and_I_mul (z : ℂ) (hz : z ≠ 0) :
    fderiv ℝ sinArg z z = 0 ∧ fderiv ℝ sinArg z (Complex.I * z) = cosArg z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  rw [(hasFDerivAt_sinArg z hz).fderiv]
  simp [Complex.inner, cosArg]
  constructor
  · field_simp; nlinarith
  · field_simp; ring

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem inner_apply_left_eq_neg_of_skew {J : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (v w : W) : ⟪J v, w⟫ = -⟪v, J w⟫ := by
  rw [hJ v w]; simp
theorem apply_apply_eq_neg_of_comp_self_eq_neg_one {J : W →L[ℝ] W} (hsq : J ∘L J = -1) (v : W) : J (J v) = -v := by
  have := congrArg (fun T => T v) hsq; simpa using this
theorem inner_apply_apply_of_skew_of_sq_eq_neg_one {J : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (hsq : J ∘L J = -1) (v w : W) :
    ⟪J v, J w⟫ = ⟪v, w⟫ := by
  rw [inner_apply_left_eq_neg_of_skew hJ, apply_apply_eq_neg_of_comp_self_eq_neg_one hsq]; simp
theorem inner_self_apply_eq_zero_of_skew {J : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (v : W) : ⟪v, J v⟫ = 0 := by
  have h := inner_apply_left_eq_neg_of_skew hJ v v; rw [real_inner_comm] at h; linarith
theorem norm_eq_of_inner_self_eq {v : W} {w : W'} (h : ⟪w, w⟫ = ⟪v, v⟫) : ‖w‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, h]
theorem norm_smul_add_smul_apply_eq_of_sq_add_sq {J : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (hsq : J ∘L J = -1) (a b : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) (w : W) : ‖a • w + b • J w‖ = ‖w‖ := by
  have h1 := inner_self_apply_eq_zero_of_skew hJ w
  have h1' : ⟪J w, w⟫ = 0 := by rw [real_inner_comm]; exact h1
  have h2 := inner_apply_apply_of_skew_of_sq_eq_neg_one hJ hsq w w
  apply norm_eq_of_inner_self_eq
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h2, h1, h1']
  linear_combination ⟪w, w⟫ * hab
theorem angularRotation_apply (J : W →L[ℝ] W) (z : ℂ) (w : W) : angularRotation J z w = cosArg z • w - sinArg z • J w := by
  simp [angularRotation, cosArg, sinArg]
theorem norm_angularRotation_apply {J : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (hsq : J ∘L J = -1) {z : ℂ} (hz : z ≠ 0)
    (w : W) : ‖angularRotation J z w‖ = ‖w‖ := by
  rw [angularRotation_apply, sub_eq_add_neg, ← neg_smul]
  exact norm_smul_add_smul_apply_eq_of_sq_add_sq hJ hsq _ _ (by rw [neg_sq]; exact cosArg_sq_add_sinArg_sq z hz) w
theorem inner_apply_apply_of_adjoint_comp_eq_one {g : W →L[ℝ] W'} {gs : W' →L[ℝ] W} (hadj : IsAdjointPair g gs) (h : gs ∘L g = 1) (v w : W) :
    ⟪g v, g w⟫ = ⟪v, w⟫ := by
  rw [hadj]
  have := congrArg (fun T => T w) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at this
  rw [this]
theorem inner_adjoint_apply_of_comp_adjoint_eq_one {g : W →L[ℝ] W'} {gs : W' →L[ℝ] W} (hadj : IsAdjointPair g gs) (h : g ∘L gs = 1) (v w : W') :
    ⟪gs v, gs w⟫ = ⟪v, w⟫ := by
  rw [← hadj]
  have := congrArg (fun T => T v) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at this
  rw [this]
end

theorem weightedNormSq_zero_zero_congr_norm {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
    [NormedSpace ℝ A'] (h : ℂ → A) (h' : ℂ → A') (H : ∀ z, z ≠ 0 → ‖h z‖ = ‖h' z‖) :
    weightedNormSq 0 0 h = weightedNormSq 0 0 h' := by
  unfold weightedNormSq
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
  simp [weightedNormIntegrand, scaledJetNormSq, H z hz]

theorem eventuallyEq_zero_of_support_subset_innerDisk {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A}
    (hf : ∀ z, f z ≠ 0 → z ∈ innerDisk) {z : ℂ} (hz : 1 / 4 < ‖z‖) : f =ᶠ[𝓝 z] 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
  by_contra h
  have := hf w h
  simp only [innerDisk, Set.mem_setOf_eq] at this
  linarith

theorem eq_zero_and_fderiv_eq_zero_of_support_subset_innerDisk {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A}
    (hf : ∀ z, f z ≠ 0 → z ∈ innerDisk) {z : ℂ} (hz : 1 / 4 < ‖z‖) : f z = 0 ∧ fderiv ℝ f z = 0 := by
  have h := eventuallyEq_zero_of_support_subset_innerDisk hf hz
  refine ⟨h.eq_of_nhds, ?_⟩
  rw [h.fderiv_eq]
  simp

theorem lengthScale_eq_norm (hW : ScaleFunctionsProperties) : ∀ z ∈ originComplement, ‖z‖ ≤ 1 / 2 → lengthScale z = ‖z‖ := by
  obtain ⟨-, -, -, h4, -⟩ := hW
  exact fun z hz h => ((h4 z hz).2.2 h).1

theorem fderiv_lengthScale_coordDirection (hW : ScaleFunctionsProperties) {z : ℂ} (hz : z ≠ 0) (h2 : ‖z‖ < 1 / 2) :
    fderiv ℝ lengthScale z (coordDirection 0) = cosArg z ∧ fderiv ℝ lengthScale z (coordDirection 1) = sinArg z := by
  have e : lengthScale =ᶠ[𝓝 z] fun w => ‖w‖ := by
    filter_upwards [isOpen_puncturedPlane.mem_nhds (show z ∈ originComplement from hz),
      (isOpen_lt continuous_norm continuous_const).mem_nhds h2] with w hw hw2
    exact lengthScale_eq_norm hW w hw (le_of_lt hw2)
  rw [e.fderiv_eq, fderiv_norm_apply z hz, fderiv_norm_apply z hz]
  simp [coordDirection, cosArg, sinArg]

end InnerDiskCoercivity
end MonopoleEquations
