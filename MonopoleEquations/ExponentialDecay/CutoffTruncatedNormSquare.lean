import MonopoleEquations.ExponentialDecay.TruncatedSqrtRadialCutoff
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace TruncatedNormCoshWeight
open PlanarFieldEquations

def oneThirdRadius (R' R : ℝ) : ℝ := R' + (R - R') / 3
def twoThirdsRadius (R' R : ℝ) : ℝ := R' + 2 * (R - R') / 3

lemma oneThirdRadius_lt_twoThirdsRadius_and_bounds (R' R : ℝ) (h0 : 0 ≤ R') (h1 : R' < R) :
    (0 ≤ oneThirdRadius R' R ∧ oneThirdRadius R' R < twoThirdsRadius R' R) ∧ R' < oneThirdRadius R' R ∧ twoThirdsRadius R' R < R := by
  unfold oneThirdRadius twoThirdsRadius; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]

def cutoffTruncatedNormSq (f : ℂ → A) (R' R d : ℝ) (z : ℂ) : ℝ := radialCutoff (oneThirdRadius R' R) (twoThirdsRadius R' R) z * truncSqrtSubSqDivSqrt d (‖f z‖ ^ 2)

lemma contDiff_one_radialCutoff (a b : ℝ) : ContDiff ℝ 1 (radialCutoff a b) := (contDiff_radialCutoff a b).of_le (by simp)

lemma contDiff_one_cutoffTruncatedNormSq (f : ℂ → A) (R' R d : ℝ) (h0 : 0 ≤ R') (h1 : R' < R) (hd : 0 < d)
    (hf : ContDiffOn ℝ 1 f (openExterior R')) : ContDiff ℝ 1 (cutoffTruncatedNormSq f R' R d) := by
  obtain ⟨hab, ha, -⟩ := oneThirdRadius_lt_twoThirdsRadius_and_bounds R' R h0 h1
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hz : R' < ‖z‖
  · have hfz : ContDiffAt ℝ 1 f z :=
      hf.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
    exact (contDiff_one_radialCutoff _ _).contDiffAt.mul ((contDiff_one_truncSqrtSubSqDivSqrt d hd).contDiffAt.comp z (hfz.norm_sq ℝ))
  · rw [not_lt] at hz
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖z‖ < oneThirdRadius R' R by linarith)] with w hw
    simp [cutoffTruncatedNormSq, radialCutoff_eq_zero_of_norm_le _ _ hab w (le_of_lt hw)]

lemma hasCompactSupport_cutoffTruncatedNormSq (f : ℂ → A) (R' R d : ℝ) (hd : 0 < d) (hlim : Tendsto f (cocompact ℂ) (𝓝 0)) :
    HasCompactSupport (cutoffTruncatedNormSq f R' R d) := by
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (hlim.eventually (Metric.ball_mem_nhds 0 hd))
  refine HasCompactSupport.intro hK (fun z hz => ?_)
  have h1 : ‖f z‖ < d := by simpa using hKs hz
  have h2 : ‖f z‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
  simp [cutoffTruncatedNormSq, truncSqrtSubSqDivSqrt_eq_zero_of_le_sq d _ hd h2]

lemma cutoffTruncatedNormSq_eq_of_twoThirdsRadius_le_norm (f : ℂ → A) (R' R d : ℝ) (h0 : 0 ≤ R') (h1 : R' < R) (z : ℂ) (hz : twoThirdsRadius R' R ≤ ‖z‖) :
    cutoffTruncatedNormSq f R' R d z = truncSqrtSubSqDivSqrt d (‖f z‖ ^ 2) := by
  obtain ⟨hab, -, -⟩ := oneThirdRadius_lt_twoThirdsRadius_and_bounds R' R h0 h1
  simp [cutoffTruncatedNormSq, radialCutoff_eq_one_of_le_norm _ _ hab z hz]

lemma fderiv_cutoffTruncatedNormSq_apply (f : ℂ → A) (R' R d : ℝ) (h0 : 0 ≤ R') (h1 : R' < R) (hd : 0 < d)
    (hf : ContDiffOn ℝ 1 f (openExterior R')) (z : ℂ) (hz : twoThirdsRadius R' R < ‖z‖) (v : ℂ) :
    fderiv ℝ (cutoffTruncatedNormSq f R' R d) z v = truncSqrtSubSqDivSqrtDeriv d (‖f z‖ ^ 2) * (2 * ⟪f z, fderiv ℝ f z v⟫) := by
  obtain ⟨hab, ha, -⟩ := oneThirdRadius_lt_twoThirdsRadius_and_bounds R' R h0 h1
  have hev : cutoffTruncatedNormSq f R' R d =ᶠ[𝓝 z] fun w => truncSqrtSubSqDivSqrt d (‖f w‖ ^ 2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact cutoffTruncatedNormSq_eq_of_twoThirdsRadius_le_norm f R' R d h0 h1 w (le_of_lt hw)
  rw [hev.fderiv_eq]
  have hmem : openExterior R' ∈ 𝓝 z := (isOpen_lt continuous_const continuous_norm).mem_nhds
    (show R' < ‖z‖ by linarith [hab.2])
  have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
    ((hf.differentiableOn one_ne_zero).differentiableAt hmem).hasFDerivAt
  have hc := (hasDerivAt_truncSqrtSubSqDivSqrt d hd (‖f z‖ ^ 2)).comp_hasFDerivAt z hfd.norm_sq
  rw [show (fun w => truncSqrtSubSqDivSqrt d (‖f w‖ ^ 2)) = truncSqrtSubSqDivSqrt d ∘ (fun w => ‖f w‖ ^ 2) from rfl, hc.fderiv]
  simp

lemma fderiv_cutoffTruncatedNormSq_sq_le (f : ℂ → A) (R' R d : ℝ) (h0 : 0 ≤ R') (h1 : R' < R) (hd : 0 < d)
    (hf : ContDiffOn ℝ 1 f (openExterior R')) (z : ℂ) (hz : twoThirdsRadius R' R < ‖z‖) (v : ℂ) :
    fderiv ℝ (cutoffTruncatedNormSq f R' R d) z v ^ 2 ≤ ‖fderiv ℝ f z v‖ ^ 2 := by
  rw [fderiv_cutoffTruncatedNormSq_apply f R' R d h0 h1 hd hf z hz v]
  have hb := abs_truncSqrtSubSqDivSqrtDeriv_sq_mul_le_one d ‖f z‖ hd (norm_nonneg _)
  have hi := abs_real_inner_le_norm (f z) (fderiv ℝ f z v)
  have k : |truncSqrtSubSqDivSqrtDeriv d (‖f z‖ ^ 2) * (2 * ⟪f z, fderiv ℝ f z v⟫)| ≤ ‖fderiv ℝ f z v‖ := by
    calc |truncSqrtSubSqDivSqrtDeriv d (‖f z‖ ^ 2) * (2 * ⟪f z, fderiv ℝ f z v⟫)|
        = |truncSqrtSubSqDivSqrtDeriv d (‖f z‖ ^ 2)| * (2 * |⟪f z, fderiv ℝ f z v⟫|) := by rw [abs_mul, abs_mul, abs_two]
      _ ≤ |truncSqrtSubSqDivSqrtDeriv d (‖f z‖ ^ 2)| * (2 * (‖f z‖ * ‖fderiv ℝ f z v‖)) := by gcongr
      _ = (|truncSqrtSubSqDivSqrtDeriv d (‖f z‖ ^ 2)| * (2 * ‖f z‖)) * ‖fderiv ℝ f z v‖ := by ring
      _ ≤ 1 * ‖fderiv ℝ f z v‖ := by gcongr
      _ = ‖fderiv ℝ f z v‖ := one_mul _
  have := pow_le_pow_left₀ (abs_nonneg _) k 2
  rwa [sq_abs] at this

lemma measurableSet_closedExterior (R : ℝ) : MeasurableSet (closedExterior R) := measurableSet_le measurable_const measurable_norm

lemma integrable_cutoffTruncatedNormSq_sq_mul_coshWeight (f : ℂ → A) (R' R d : ℝ) (h0 : 0 ≤ R') (h1 : R' < R) (hd : 0 < d)
    (hf : ContDiffOn ℝ 1 f (openExterior R')) (hlim : Tendsto f (cocompact ℂ) (𝓝 0)) :
    Integrable (fun z => cutoffTruncatedNormSq f R' R d z ^ 2 * coshWeight z) :=
  (((contDiff_one_cutoffTruncatedNormSq f R' R d h0 h1 hd hf).continuous.pow 2).mul continuous_coshWeight).integrable_of_hasCompactSupport
    ((hasCompactSupport_cutoffTruncatedNormSq f R' R d hd hlim).mono (fun y hy => by
      simp only [Function.mem_support] at hy ⊢; intro hh; apply hy; simp [hh]))

lemma integral_cutoffTruncatedNormSq_sq_mul_coshWeight_le (hW : CoshWeightedL2Inequality) (f : ℂ → A) (R' R d : ℝ) (h0 : 0 ≤ R') (h1 : R' < R) (hd : 0 < d)
    (hf : ContDiffOn ℝ 1 f (openExterior R')) (hlim : Tendsto f (cocompact ℂ) (𝓝 0))
    (hint : IntegrableOn (fun z => (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z) (closedExterior R)) :
    ∫ z in closedExterior R, cutoffTruncatedNormSq f R' R d z ^ 2 * coshWeight z ≤
      2 * ∫ z in closedExterior R, (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z := by
  obtain ⟨-, -, hb⟩ := oneThirdRadius_lt_twoThirdsRadius_and_bounds R' R h0 h1
  have key := hW (cutoffTruncatedNormSq f R' R d) R (by linarith) (contDiff_one_cutoffTruncatedNormSq f R' R d h0 h1 hd hf) (hasCompactSupport_cutoffTruncatedNormSq f R' R d hd hlim)
  refine le_trans key (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine integral_mono_of_nonneg (Eventually.of_forall fun z =>
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (coshWeight_pos z).le) hint ?_
  refine (ae_restrict_iff' (measurableSet_closedExterior R)).2 (Eventually.of_forall fun z hz => ?_)
  have hz' : twoThirdsRadius R' R < ‖z‖ := lt_of_lt_of_le hb hz
  exact mul_le_mul_of_nonneg_right (add_le_add (fderiv_cutoffTruncatedNormSq_sq_le f R' R d h0 h1 hd hf z hz' 1)
    (fderiv_cutoffTruncatedNormSq_sq_le f R' R d h0 h1 hd hf z hz' Complex.I)) (coshWeight_pos z).le

end TruncatedNormCoshWeight
end MonopoleEquations
