import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace PuncturedPlaneCutoffEstimates

theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := Real.exp_pos _

theorem ae_mem_puncturedPlane : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ originComplement := by
  filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
  exact hz

theorem aestronglyMeasurable_of_continuousOn_puncturedPlane {E : Type} [NormedAddCommGroup E] {F : ℂ → E} (hF : ContinuousOn F originComplement) :
    AEStronglyMeasurable F volume := by
  have := hF.aestronglyMeasurable (μ := volume) isOpen_puncturedPlane.measurableSet
  rwa [originComplement, restrict_compl_singleton] at this

def weightedJetDensity {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (z : ℂ) : ℝ :=
  ‖f z‖ ^ 2 / lengthScale z ^ 2 + ‖fderiv ℝ f z‖ ^ 2

theorem integrable_weightedJetDensity [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A}
    (hf : IsRapidlyDecaying f) : Integrable (weightedJetDensity f) := by
  obtain ⟨-, -, -, h4, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) A A A
  have := ((h4 (-2) f (hf (-2))).2.2.2.2 0 1 (by norm_num))
  refine this.congr (Eventually.of_forall fun z => ?_)
  have hl := lengthScale_pos z
  simp only [weightedNormIntegrand, scaledJetNormSq, weightedJetDensity, Finset.sum_range_succ, Finset.sum_range_zero, norm_iteratedFDeriv_one,
    norm_iteratedFDeriv_zero, mul_zero, Real.rpow_zero, one_mul, pow_zero, pow_one, zero_add]
  field_simp

theorem weightedJetDensity_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (z : ℂ) :
    0 ≤ weightedJetDensity f z := by unfold weightedJetDensity; positivity

theorem norm_fderiv_sq_le_weightedJetDensity {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (z : ℂ) :
    ‖fderiv ℝ f z‖ ^ 2 ≤ weightedJetDensity f z := by
  unfold weightedJetDensity; have : 0 ≤ ‖f z‖ ^ 2 / lengthScale z ^ 2 := by positivity
  linarith

theorem norm_sq_div_lengthScale_sq_le_weightedJetDensity {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (z : ℂ) :
    ‖f z‖ ^ 2 / lengthScale z ^ 2 ≤ weightedJetDensity f z := by
  unfold weightedJetDensity; nlinarith [sq_nonneg ‖fderiv ℝ f z‖]

theorem norm_sq_le_weightedJetDensity [Fact ScaleFunctionsProperties] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (z : ℂ) :
    ‖f z‖ ^ 2 ≤ weightedJetDensity f z := by
  obtain ⟨-, -, h3, -⟩ := (Fact.out : ScaleFunctionsProperties)
  have hl := lengthScale_pos z
  have h1 : lengthScale z ≤ 1 := (h3 z).2.1
  refine le_trans ?_ (norm_sq_div_lengthScale_sq_le_weightedJetDensity f z)
  rw [le_div_iff₀ (by positivity)]
  have : lengthScale z ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg ‖f z‖]

def innerCutoff (z : ℂ) : ℝ := diskCutoff ((4 : ℂ) * z)
def outerCutoff (z : ℂ) : ℝ := 1 - diskCutoff (z / 2)

theorem norm_four_mul (z : ℂ) : ‖(4 : ℂ) * z‖ = 4 * ‖z‖ := by
  rw [norm_mul]; norm_num
theorem norm_div_two (z : ℂ) : ‖z / 2‖ = ‖z‖ / 2 := by
  rw [norm_div]; norm_num

theorem contDiff_innerCutoff [Fact ScaleFunctionsProperties] : ContDiff ℝ ∞ innerCutoff := by
  obtain ⟨h1, -⟩ := (Fact.out : ScaleFunctionsProperties)
  exact h1.comp (contDiff_const.mul contDiff_id)
theorem contDiff_outerCutoff [Fact ScaleFunctionsProperties] : ContDiff ℝ ∞ outerCutoff := by
  obtain ⟨h1, -⟩ := (Fact.out : ScaleFunctionsProperties)
  exact contDiff_const.sub (h1.comp (contDiff_id.div_const _))

theorem innerCutoff_spec [Fact ScaleFunctionsProperties] (z : ℂ) : 0 ≤ innerCutoff z ∧ innerCutoff z ≤ 1 ∧ (‖z‖ ≤ 1 / 8 → innerCutoff z = 1) ∧
    (1 / 4 ≤ ‖z‖ → innerCutoff z = 0) := by
  obtain ⟨-, h2, -⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨a, b, c, d⟩ := h2 ((4 : ℂ) * z)
  refine ⟨a, b, fun h => c ?_, fun h => d ?_⟩ <;> rw [norm_four_mul] <;> linarith
theorem outerCutoff_spec [Fact ScaleFunctionsProperties] (z : ℂ) : 0 ≤ outerCutoff z ∧ outerCutoff z ≤ 1 ∧ (‖z‖ ≤ 1 → outerCutoff z = 0) ∧
    (2 ≤ ‖z‖ → outerCutoff z = 1) := by
  obtain ⟨-, h2, -⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨a, b, c, d⟩ := h2 (z / 2)
  refine ⟨by unfold outerCutoff; linarith, by unfold outerCutoff; linarith, fun h => ?_, fun h => ?_⟩
  · unfold outerCutoff; rw [c (by rw [norm_div_two]; linarith)]; ring
  · unfold outerCutoff; rw [d (by rw [norm_div_two]; linarith)]; ring

theorem fderiv_eq_zero_of_eqOn_const {φ : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O) {c : ℝ} (h : ∀ w ∈ O, φ w = c)
    {z : ℂ} (hz : z ∈ O) : fderiv ℝ φ z = 0 := by
  have : φ =ᶠ[𝓝 z] fun _ => c := Filter.eventually_of_mem (hO.mem_nhds hz) h
  rw [this.fderiv_eq]; exact fderiv_const_apply c

theorem fderiv_innerCutoff_eq_zero [Fact ScaleFunctionsProperties] {z : ℂ} (hz : ‖z‖ < 1 / 8 ∨ 1 / 4 < ‖z‖) : fderiv ℝ innerCutoff z = 0 := by
  rcases hz with hz | hz
  · exact fderiv_eq_zero_of_eqOn_const (isOpen_lt continuous_norm continuous_const)
      (fun w (hw : ‖w‖ < 1 / 8) => (innerCutoff_spec w).2.2.1 hw.le) hz
  · exact fderiv_eq_zero_of_eqOn_const (isOpen_lt continuous_const continuous_norm)
      (fun w (hw : 1 / 4 < ‖w‖) => (innerCutoff_spec w).2.2.2 hw.le) hz
theorem fderiv_outerCutoff_eq_zero [Fact ScaleFunctionsProperties] {z : ℂ} (hz : ‖z‖ < 1 ∨ 2 < ‖z‖) : fderiv ℝ outerCutoff z = 0 := by
  rcases hz with hz | hz
  · exact fderiv_eq_zero_of_eqOn_const (isOpen_lt continuous_norm continuous_const)
      (fun w (hw : ‖w‖ < 1) => (outerCutoff_spec w).2.2.1 hw.le) hz
  · exact fderiv_eq_zero_of_eqOn_const (isOpen_lt continuous_const continuous_norm)
      (fun w (hw : 2 < ‖w‖) => (outerCutoff_spec w).2.2.2 hw.le) hz

theorem isScaledDerivBounded_innerCutoff [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] : IsScaledDerivBounded 0 innerCutoff := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, h10, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) ℝ ℝ ℝ
  obtain ⟨-, -, -, h4, -⟩ := (Fact.out : ScaleFunctionsProperties)
  refine h10 innerCutoff 0 {z | ‖z‖ < 1 / 8} {z | 1 / 4 < ‖z‖} (fun _ => 1) (fun _ => 0) contDiff_innerCutoff.contDiffOn
    (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_const continuous_norm)
    ⟨9, fun z hz hr => ?_⟩ (fun w hw => (innerCutoff_spec w).2.2.1 (le_of_lt hw))
    (fun w hw => (innerCutoff_spec w).2.2.2 (le_of_lt hw)) (h1 1) (h1 0)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have e := ((h4 z hz).2.2 (by linarith [hc.2])).2.2
  have hl : Real.log ‖z‖⁻¹ ≤ ‖z‖⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hz0)
  rw [Real.log_inv] at hl
  have : ‖z‖⁻¹ ≤ 8 := by rw [inv_le_comm₀ hz0 (by norm_num)]; linarith [hc.1]
  linarith

theorem isScaledDerivBounded_outerCutoff [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] : IsScaledDerivBounded 0 outerCutoff := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, h10, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) ℝ ℝ ℝ
  obtain ⟨-, -, h3, -⟩ := (Fact.out : ScaleFunctionsProperties)
  refine h10 outerCutoff 0 {z | ‖z‖ < 1} {z | 2 < ‖z‖} (fun _ => 0) (fun _ => 1) contDiff_outerCutoff.contDiffOn
    (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_const continuous_norm)
    ⟨3, fun z hz hr => ?_⟩ (fun w hw => (outerCutoff_spec w).2.2.1 (le_of_lt hw))
    (fun w hw => (outerCutoff_spec w).2.2.2 (le_of_lt hw)) (h1 0) (h1 1)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have e := ((h3 z).2.2.2.2.2.2 hc.1).2.2
  linarith [hc.2]

theorem exists_norm_fderiv_sq_le_of_isScaledDerivBounded [Fact ScaleFunctionsProperties] {φ : ℂ → ℝ} (h : IsScaledDerivBounded 0 φ) : ∃ K, 0 ≤ K ∧ ∀ z ∈ originComplement, 1 / 8 ≤ ‖z‖ →
    ‖fderiv ℝ φ z‖ ^ 2 ≤ K := by
  obtain ⟨-, -, -, h4, -⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨C, hC⟩ := h.scaledJetNormSq_le 1
  refine ⟨64 * |C|, by positivity, fun z hz h8 => ?_⟩
  have e1 := hC z hz
  rw [mul_zero, Real.rpow_zero, mul_one] at e1
  have e2 : (lengthScale z * ‖fderiv ℝ φ z‖) ^ 2 ≤ scaledJetNormSq 1 φ z := by
    unfold scaledJetNormSq
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_one, norm_iteratedFDeriv_one]
    nlinarith [sq_nonneg (lengthScale z ^ 0 * ‖iteratedFDeriv ℝ 0 φ z‖)]
  have e3 : 1 / 8 ≤ lengthScale z := le_trans (le_min h8 (by norm_num)) (h4 z hz).2.1
  have e4 : (1 / 8) ^ 2 * ‖fderiv ℝ φ z‖ ^ 2 ≤ (lengthScale z * ‖fderiv ℝ φ z‖) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) e3 2) (sq_nonneg _)
  nlinarith [le_abs_self C]

theorem isRapidlyDecaying_smul [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {φ : ℂ → ℝ}
    {f : ℂ → A} (hφ : IsScaledDerivBounded 0 φ) (hf : IsRapidlyDecaying f) : IsRapidlyDecaying fun z => φ z • f z := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) ℝ A A
  intro p
  have := h6 (ContinuousLinearMap.lsmul ℝ ℝ) 0 p φ f hφ (hf p)
  simpa using this

theorem isRapidlyDecaying_mul [Fact ScaledDerivBoundedCalculus] {φ : ℂ → ℝ} {f : ℂ → ℝ} (hφ : IsScaledDerivBounded 0 φ) (hf : IsRapidlyDecaying f) :
    IsRapidlyDecaying fun z => φ z * f z := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) ℝ ℝ ℝ
  intro p
  have := h6 (ContinuousLinearMap.mul ℝ ℝ) 0 p φ f hφ (hf p)
  simpa using this

theorem isRapidlyDecaying_norm_sq [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] {g : ℂ → A}
    (hg : IsRapidlyDecaying g) : IsRapidlyDecaying fun z => ‖g z‖ ^ 2 := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) A A ℝ
  intro p
  have := h6 (innerSL ℝ) (p / 2) (p / 2) g g (hg _) (hg _)
  rw [add_halves] at this
  convert this using 2 with z
  rw [← real_inner_self_eq_norm_sq]; rfl

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = Real.sinh / Real.cosh := funext fun y => Real.tanh_eq_sinh_div_cosh y
  rw [e]
  refine h.congr_deriv ?_
  rw [Pi.div_apply, eq_sub_iff_add_eq, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hc)]
  ring

theorem fderiv_tanh_re_apply_one (z : ℂ) :
    fderiv ℝ (fun w : ℂ => Real.tanh w.re) z 1 = 1 - Real.tanh z.re ^ 2 := by
  have h := (hasDerivAt_tanh z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  rw [show (fun w : ℂ => Real.tanh w.re) = Real.tanh ∘ Complex.re from rfl, h.fderiv]
  simp

theorem fderiv_tanh_im_apply_I (z : ℂ) :
    fderiv ℝ (fun w : ℂ => Real.tanh w.im) z Complex.I = 1 - Real.tanh z.im ^ 2 := by
  have h := (hasDerivAt_tanh z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  rw [show (fun w : ℂ => Real.tanh w.im) = Real.tanh ∘ Complex.im from rfl, h.fderiv]
  simp

theorem tanh_sq_le_one (x : ℝ) : Real.tanh x ^ 2 ≤ 1 := (Real.tanh_sq_lt_one x).le

end PuncturedPlaneCutoffEstimates
end MonopoleEquations
