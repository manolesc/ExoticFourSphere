import MonopoleEquations.RadialAndCylinderGauges.CoshWeightPointwiseInequality
open scoped ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace CoshWeightIntegralBound
open PlanarFieldEquations

def sqRadiusCutoff (R : ℝ) (n : ℕ) (x : ℝ) : ℝ := Real.smoothTransition (((n : ℝ) + 1) * (x - R ^ 2) + 1)

lemma contDiff_sqRadiusCutoff (R : ℝ) (n : ℕ) : ContDiff ℝ 1 (sqRadiusCutoff R n) := by
  have : ContDiff ℝ 1 (fun x : ℝ => ((n : ℝ) + 1) * (x - R ^ 2) + 1) := by fun_prop
  exact Real.smoothTransition.contDiff.comp this

lemma monotone_sqRadiusCutoff (R : ℝ) (n : ℕ) : Monotone (sqRadiusCutoff R n) := fun a b h =>
  Real.smoothTransition.monotone (by have : (0 : ℝ) ≤ n + 1 := by positivity
                                     nlinarith)

lemma sqRadiusCutoff_nonneg (R : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ sqRadiusCutoff R n x := Real.smoothTransition.nonneg _

lemma sqRadiusCutoff_le_one (R : ℝ) (n : ℕ) (x : ℝ) : sqRadiusCutoff R n x ≤ 1 := Real.smoothTransition.le_one _

lemma normSqReIm_eq (z : ℂ) : normSqReIm z = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; rfl

lemma continuous_normSqReIm : Continuous normSqReIm :=
  (Complex.continuous_re.mul Complex.continuous_re).add (Complex.continuous_im.mul Complex.continuous_im)

lemma tendsto_sqRadiusCutoff_indicator (R : ℝ) (hR : 0 ≤ R) (z : ℂ) :
    Tendsto (fun n => sqRadiusCutoff R n (normSqReIm z)) atTop (𝓝 ({z : ℂ | R ≤ ‖z‖}.indicator 1 z)) := by
  by_cases h : R ≤ ‖z‖
  · rw [Set.indicator_of_mem (by exact h)]
    have e : ∀ n : ℕ, sqRadiusCutoff R n (normSqReIm z) = 1 := fun n => Real.smoothTransition.one_of_one_le (by
      rw [normSqReIm_eq]
      have : R ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hR h 2
      have : (0 : ℝ) ≤ n + 1 := by positivity
      nlinarith)
    simp only [e, Pi.one_apply]; exact tendsto_const_nhds
  · rw [Set.indicator_of_notMem (by exact h)]
    rw [not_le] at h
    have hlt : normSqReIm z < R ^ 2 := by rw [normSqReIm_eq]; exact pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
    have hpos : 0 < R ^ 2 - normSqReIm z := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (R ^ 2 - normSqReIm z))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    symm; apply Real.smoothTransition.zero_of_nonpos
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 / (R ^ 2 - normSqReIm z) < n + 1 := by linarith
    rw [div_lt_iff₀ hpos] at this
    nlinarith

lemma tendsto_integral_sqRadiusCutoff_mul (R : ℝ) (hR : 0 ≤ R) (g : ℂ → ℝ) (hg : Integrable g) :
    Tendsto (fun n : ℕ => ∫ z, sqRadiusCutoff R n (normSqReIm z) * g z) atTop (𝓝 (∫ z in {z : ℂ | R ≤ ‖z‖}, g z)) := by
  have hS : MeasurableSet {z : ℂ | R ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm
  rw [← integral_indicator hS]
  apply tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
  · intro n
    exact (((contDiff_sqRadiusCutoff R n).continuous.comp continuous_normSqReIm).aestronglyMeasurable).mul hg.aestronglyMeasurable
  · exact hg.norm
  · intro n
    refine Eventually.of_forall (fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sqRadiusCutoff_nonneg R n _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sqRadiusCutoff_le_one R n _)
  · refine Eventually.of_forall (fun z => ?_)
    have := (tendsto_sqRadiusCutoff_indicator R hR z).mul_const (g z)
    convert this using 2
    by_cases h : R ≤ ‖z‖ <;> simp [Set.indicator, h]

end CoshWeightIntegralBound
open CoshWeightIntegralBound PlanarFieldEquations

theorem coshWeightedL2Inequality_of_dbarL2Estimates [Fact DbarIntegralIdentities] : CoshWeightedL2Inequality := by
  intro f R hR hf hfc
  have hL : DbarIntegralIdentities := Fact.out
  have hdt : Continuous (derivAlongReal f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdh : Continuous (derivAlongImag f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun z => f z ^ 2 * coshWeight z) :=
    ((hf.continuous.pow 2).mul continuous_coshWeight).integrable_of_hasCompactSupport
      (hfc.mono (fun y hy => by
        simp only [Function.mem_support] at hy ⊢; intro h; apply hy; simp [h]))
  have i2 : Integrable (fun z => (derivAlongReal f z ^ 2 + derivAlongImag f z ^ 2) * coshWeight z) :=
    (((hdt.pow 2).add (hdh.pow 2)).mul continuous_coshWeight).integrable_of_hasCompactSupport
      (HasCompactSupport.mono' hfc (fun y hy => by
        by_contra h; apply hy; simp [derivAlongReal, derivAlongImag, fderiv_eq_zero_of_not_mem_tsupport h]))
  have key : ∀ n : ℕ, ∫ z, sqRadiusCutoff R n (normSqReIm z) * (f z ^ 2 * coshWeight z) ≤
      2 * ∫ z, sqRadiusCutoff R n (normSqReIm z) * ((derivAlongReal f z ^ 2 + derivAlongImag f z ^ 2) * coshWeight z) := fun n =>
    integral_cutoff_sq_mul_coshWeight_le hL _ (contDiff_sqRadiusCutoff R n) (monotone_sqRadiusCutoff R n) (sqRadiusCutoff_nonneg R n) f hf hfc
  exact le_of_tendsto_of_tendsto' (tendsto_integral_sqRadiusCutoff_mul R hR _ i1) ((tendsto_integral_sqRadiusCutoff_mul R hR _ i2).const_mul 2) key

instance instFactCoshWeightedL2Inequality [Fact DbarIntegralIdentities] : Fact CoshWeightedL2Inequality := ⟨coshWeightedL2Inequality_of_dbarL2Estimates⟩

end MonopoleEquations
