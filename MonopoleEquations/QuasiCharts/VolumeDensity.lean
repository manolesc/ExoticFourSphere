import MonopoleEquations.QuasiCharts.TubeModelDefs
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal
open Set Metric Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace FundamentalDomainVolume

theorem volumeDensity_nonneg [Fact IsModelMetric] (z : ℂ) : 0 ≤ volumeDensity z := by
  have h := (Fact.out : IsModelMetric).cosh_bounds (modelCoordinate z)
  unfold volumeDensity
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (by linarith [h.1]) (by linarith [h.2.2.2.1]))) (abs_nonneg _)

theorem continuousAt_volumeDensity [Fact IsRadialChange] [Fact IsModelMetric] (z : ℂ) (hz : z ≠ 0) : ContinuousAt volumeDensity z := by
  obtain ⟨-, hzt, -, -, hne, -⟩ := (Fact.out : IsRadialChange).smooth_of_ne_zero z hz
  have hd : ContDiffAt ℝ ∞ modelCoordinate z := hzt.self_of_nhds
  have hc : ContinuousAt modelCoordinate z := hd.continuousAt
  have hsg : ContinuousAt logConformalFactor (modelCoordinate z) :=
    ((Fact.out : IsModelMetric).contDiff.2.2.2.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hne)
  have hP := (Fact.out : IsModelMetric).contDiff.2.1.continuous
  have hQ := (Fact.out : IsModelMetric).contDiff.2.2.1.continuous
  have hf : ContinuousAt (fderiv ℝ modelCoordinate) z := (hd.fderiv_right (m := 0) (by simp)).continuousAt
  have hdet : ContinuousAt (fun w => (fderiv ℝ modelCoordinate w).det) z :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hf
  unfold volumeDensity
  exact ((Real.continuous_exp.continuousAt.comp ((hsg.comp hc).const_mul 2)).mul
    ((hP.continuousAt.comp hc).mul (hQ.continuousAt.comp hc))).mul hdet.abs

theorem exists_volumeDensity_le_of_le_norm_of_norm_le [Fact IsRadialChange] [Fact IsModelMetric] (R : ℝ) :
    ∃ C, ∀ z : ℂ, 1 / 8 ≤ ‖z‖ → ‖z‖ ≤ R → volumeDensity z ≤ C := by
  have hK : IsCompact {z : ℂ | 1 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => by simpa using hz.2)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := volumeDensity) fun z hz =>
    (continuousAt_volumeDensity z (by rintro rfl; norm_num at hz)).continuousWithinAt
  exact ⟨C, fun z h1 h2 => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC z ⟨h1, h2⟩)⟩

theorem modelCoordinate_eq_smul_of_norm_le [Fact IsRadialChange] (w : ℂ) (hw : ‖w‖ ≤ 1 / 8) : modelCoordinate w = ((8 : ℝ) * ‖w‖ ^ 2) • w := by
  by_cases h : w = 0
  · subst h; simp [modelCoordinate]
  · simp only [modelCoordinate]; rw [(Fact.out : IsRadialChange).radialFactor_eq_of_norm_le w h hw]

theorem det_fderiv_norm_sq_smul_self (z : ℂ) :
    (fderiv ℝ (fun w : ℂ => ((8 : ℝ) * ‖w‖ ^ 2) • w) z).det = 192 * ‖z‖ ^ 4 := by
  have hD := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (8 : ℝ)).smul (hasFDerivAt_id z)
  rw [show (fun w : ℂ => ((8 : ℝ) * ‖w‖ ^ 2) • w) = (fun y : ℂ => (8 : ℝ) * ‖y‖ ^ 2) • id from rfl,
    hD.fderiv]
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  have h1 : ((‖z‖ : ℂ) ^ 2).re = ‖z‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h2 : ((‖z‖ : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  rw [h1, h2, show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, hn]
  ring

end FundamentalDomainVolume
end TubeModelGeometry
end MonopoleEquations
