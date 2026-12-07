import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
import MonopoleEquations.WeightedAnalysis.GenericPerturbations
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace OuterWeightedDecay
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane

section
variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A''] [Fact ScaledDerivBoundedCalculus]
theorem isScaledDerivBounded_const (c : A) : IsScaledDerivBounded 0 (fun _ : ℂ => c) := ((Fact.out : ScaledDerivBoundedCalculus) A A A).1 c
theorem isScaledDerivBounded_congr {p : ℝ} {f g : ℂ → A} (h : IsScaledDerivBounded p f) (he : EqOn f g originComplement) : IsScaledDerivBounded p g :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.1 p f g h he
theorem isScaledDerivBounded_clm_comp (L : A →L[ℝ] A') {p : ℝ} {f : ℂ → A} (h : IsScaledDerivBounded p f) : IsScaledDerivBounded p (fun z => L (f z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A').2.2.2.2.1 L p f h
theorem isScaledDerivBounded_bilinear (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ} {f : ℂ → A} {g : ℂ → A'} (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded q g) :
    IsScaledDerivBounded (p + q) (fun z => L (f z) (g z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A'').2.2.2.2.2.1 L p q f g hf hg
theorem isScaledDerivBounded_contDiff_comp [FiniteDimensional ℝ A] (G : A → A') (hG : ContDiff ℝ ∞ G) {f : ℂ → A} (hf : IsScaledDerivBounded 0 f) :
    IsScaledDerivBounded 0 (G ∘ f) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A').2.2.2.2.2.2.2.2.1 f G inferInstance hG hf
theorem isScaledDerivBounded_of_eqOn_cover {f : ℂ → A} {p : ℝ} {O O' : Set ℂ} {g g' : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (hO : IsOpen O)
    (hO' : IsOpen O') (hR : ∃ R, ∀ z ∈ originComplement, R < slowWeight z → z ∈ O ∪ O') (he : EqOn f g O) (he' : EqOn f g' O')
    (hg : IsScaledDerivBounded p g) (hg' : IsScaledDerivBounded p g') : IsScaledDerivBounded p f :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.1 f p O O' g g' hf hO hO' hR he he' hg hg'
end

section
variable [Fact ScaleFunctionsProperties]
theorem contDiff_cutoff : ContDiff ℝ ∞ diskCutoff := (Fact.out : ScaleFunctionsProperties).1
theorem cutoff_nonneg (z : ℂ) : 0 ≤ diskCutoff z := ((Fact.out : ScaleFunctionsProperties).2.1 z).1
theorem cutoff_le_one (z : ℂ) : diskCutoff z ≤ 1 := ((Fact.out : ScaleFunctionsProperties).2.1 z).2.1
theorem cutoff_eq_one_of_norm_le_half {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : diskCutoff z = 1 := ((Fact.out : ScaleFunctionsProperties).2.1 z).2.2.1 h
theorem cutoff_eq_zero_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : diskCutoff z = 0 := ((Fact.out : ScaleFunctionsProperties).2.1 z).2.2.2 h
theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).1
theorem cutoff_neg (z : ℂ) : diskCutoff (-z) = diskCutoff z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.1
theorem lengthScale_eq_one_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : lengthScale z = 1 := (((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.2.2.2 h).1
theorem min_norm_one_le_lengthScale {z : ℂ} (hz : z ∈ originComplement) : min ‖z‖ 1 ≤ lengthScale z := ((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz).2.1
theorem isWeight_lengthScale : IsWeight lengthScale := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1
theorem isScaledDerivBounded_re_div_norm : IsScaledDerivBounded 0 (fun z : ℂ => z.re / ‖z‖) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem isScaledDerivBounded_im_div_norm : IsScaledDerivBounded 0 (fun z : ℂ => z.im / ‖z‖) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.2.2.2.2.2

theorem slowWeight_le_two_add_inv {a : ℝ} (ha : 0 < a) {z : ℂ} (h1 : a ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) : slowWeight z ≤ 2 + a⁻¹ := by
  have hz : 0 < ‖z‖ := ha.trans_le h1
  have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz.le h2
  have hl' : 1 - ‖z‖⁻¹ ≤ Real.log ‖z‖ := Real.one_sub_inv_le_log_of_pos hz
  have hinv : ‖z‖⁻¹ ≤ a⁻¹ := inv_anti₀ ha h1
  have hs : √(1 + ‖z‖ ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith [norm_nonneg z]
  have hc := cutoff_nonneg z
  have hc' := cutoff_le_one z
  have : -(diskCutoff z * Real.log ‖z‖) ≤ ‖z‖⁻¹ := by nlinarith
  simp only [slowWeight]; linarith

theorem exists_norm_lt_or_one_lt_of_lt_slowWeight {a : ℝ} (ha : 0 < a) : ∃ R, ∀ z ∈ originComplement, R < slowWeight z → z ∈ {z : ℂ | ‖z‖ < a} ∪ {z : ℂ | 1 < ‖z‖} := by
  refine ⟨2 + a⁻¹, fun z _ hz => ?_⟩
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h
  exact absurd (slowWeight_le_two_add_inv ha h.1 h.2) (not_le.2 hz)
end

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
theorem one_le_coshWeight (z : ℂ) : 1 ≤ coshWeight z := by
  have := Real.one_le_cosh z.re; have := Real.one_le_cosh z.im; unfold coshWeight; nlinarith
theorem coshWeight_neg (z : ℂ) : coshWeight (-z) = coshWeight z := by simp [coshWeight]
theorem contDiff_coshWeight : ContDiff ℝ ∞ coshWeight :=
  (Real.contDiff_cosh.comp Complex.reCLM.contDiff).mul (Real.contDiff_cosh.comp Complex.imCLM.contDiff)
theorem contDiff_sqrt_coshWeight : ContDiff ℝ ∞ (fun z => √(coshWeight z)) :=
  contDiff_iff_contDiffAt.2 fun z => contDiff_coshWeight.contDiffAt.sqrt (coshWeight_pos z).ne'

theorem hasFDerivAt_sqrt_coshWeight (z : ℂ) : HasFDerivAt (fun z => √(coshWeight z))
    ((√(coshWeight z) * (Real.tanh z.re / 2)) • Complex.reCLM + (√(coshWeight z) * (Real.tanh z.im / 2)) • Complex.imCLM) z := by
  have h1 : HasFDerivAt (fun z : ℂ => Real.cosh z.re) (Real.sinh z.re • Complex.reCLM) z :=
    (Real.hasDerivAt_cosh z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => Real.cosh z.im) (Real.sinh z.im • Complex.imCLM) z :=
    (Real.hasDerivAt_cosh z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have hW := h1.mul h2
  have hs := (Real.hasDerivAt_sqrt (coshWeight_pos z).ne').comp_hasFDerivAt z hW
  refine hs.congr_fderiv ?_
  have hs2 : √(coshWeight z) ^ 2 = Real.cosh z.re * Real.cosh z.im := Real.sq_sqrt (coshWeight_pos z).le
  have hsp : 0 < √(coshWeight z) := Real.sqrt_pos.2 (coshWeight_pos z)
  have c1 := Real.cosh_pos z.re
  have c2 := Real.cosh_pos z.im
  ext v
  simp only [coshWeight, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, Real.tanh_eq_sinh_div_cosh] at *
  field_simp
  rw [hs2]; ring

end OuterWeightedDecay
end MonopoleEquations
