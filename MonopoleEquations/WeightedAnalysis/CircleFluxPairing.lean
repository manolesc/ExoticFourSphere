import MonopoleEquations.WeightedAnalysis.CircleFluxEstimates
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace CircleFluxIntegral
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem couplingWeightedInner_eq_inner_couplingScale (t : GaugeFactor 2 2 → ℝ) (a b : GaugeAlgebra) : couplingWeightedInner t a b = ⟪a, InfinitesimalGaugeAlgebra.couplingScale (fun f => (t f)⁻¹) b⟫ := by
  rw [couplingWeightedInner, PiLp.inner_apply]; refine Finset.sum_congr rfl fun α _ => ?_
  simp [InfinitesimalGaugeAlgebra.couplingScale_apply]; ring
theorem couplingWeightedInner_comm (t : GaugeFactor 2 2 → ℝ) (a b : GaugeAlgebra) : couplingWeightedInner t a b = couplingWeightedInner t b a := by
  simp only [couplingWeightedInner]; exact Finset.sum_congr rfl fun α _ => by ring
theorem couplingWeightedInner_add_left (t : GaugeFactor 2 2 → ℝ) (a a' b : GaugeAlgebra) : couplingWeightedInner t (a + a') b = couplingWeightedInner t a b + couplingWeightedInner t a' b := by
  rw [couplingWeightedInner_eq_inner_couplingScale, couplingWeightedInner_eq_inner_couplingScale, couplingWeightedInner_eq_inner_couplingScale, inner_add_left]
theorem couplingWeightedInner_smul_left (t : GaugeFactor 2 2 → ℝ) (c : ℝ) (a b : GaugeAlgebra) : couplingWeightedInner t (c • a) b = c * couplingWeightedInner t a b := by
  rw [couplingWeightedInner_eq_inner_couplingScale, couplingWeightedInner_eq_inner_couplingScale, real_inner_smul_left]
theorem couplingWeightedInner_neg_left (t : GaugeFactor 2 2 → ℝ) (a b : GaugeAlgebra) : couplingWeightedInner t (-a) b = -couplingWeightedInner t a b := by
  rw [couplingWeightedInner_eq_inner_couplingScale, couplingWeightedInner_eq_inner_couplingScale, inner_neg_left]
theorem couplingWeightedInner_zero_left (t : GaugeFactor 2 2 → ℝ) (b : GaugeAlgebra) : couplingWeightedInner t 0 b = 0 := by
  rw [couplingWeightedInner_eq_inner_couplingScale, inner_zero_left]
theorem couplingWeightedInner_smul_right (t : GaugeFactor 2 2 → ℝ) (c : ℝ) (a b : GaugeAlgebra) : couplingWeightedInner t a (c • b) = c * couplingWeightedInner t a b := by
  rw [couplingWeightedInner_comm, couplingWeightedInner_smul_left, couplingWeightedInner_comm]
theorem couplingWeightedInner_zero_right (t : GaugeFactor 2 2 → ℝ) (a : GaugeAlgebra) : couplingWeightedInner t a 0 = 0 := by
  rw [couplingWeightedInner_comm, couplingWeightedInner_zero_left]
theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff]
  constructor <;> (refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [imaginaryUnitGauge, imaginaryUnits, Quaternion.ext_iff])
theorem couplingWeightedInner_gaugeNegationSymmetry (t : GaugeFactor 2 2 → ℝ) (a b : GaugeAlgebra) : couplingWeightedInner t (gaugeNegationSymmetry a) (gaugeNegationSymmetry b) = couplingWeightedInner t a b := by
  rw [couplingWeightedInner_eq_inner_couplingScale, couplingWeightedInner_eq_inner_couplingScale, gaugeNegationSymmetry, InfinitesimalGaugeAlgebra.couplingScale_adjointAction, InfinitesimalGaugeAlgebra.inner_adjointAction_adjointAction_of_mem_unitary imaginaryUnitGauge_mem_unitary]
theorem contDiffOn_couplingWeightedInner (t : GaugeFactor 2 2 → ℝ) {f g : ℂ → GaugeAlgebra} {s : Set ℂ} {n : ℕ∞} (hf : ContDiffOn ℝ n f s)
    (hg : ContDiffOn ℝ n g s) : ContDiffOn ℝ n (fun x => couplingWeightedInner t (f x) (g x)) s := by
  simp only [couplingWeightedInner_eq_inner_couplingScale]
  exact hf.inner ℝ ((InfinitesimalGaugeAlgebra.couplingScale fun f => (t f)⁻¹).contDiff.comp_contDiffOn hg)
theorem continuousOn_couplingWeightedInner (t : GaugeFactor 2 2 → ℝ) {f g : ℂ → GaugeAlgebra} {s : Set ℂ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => couplingWeightedInner t (f x) (g x)) s := by
  simp only [couplingWeightedInner_eq_inner_couplingScale]
  exact hf.inner ((InfinitesimalGaugeAlgebra.couplingScale fun f => (t f)⁻¹).continuous.comp_continuousOn hg)

def fieldPairing (t : GaugeFactor 2 2 → ℝ) (u w : FieldSpace) : ℝ := ∑ i, couplingWeightedInner t (u.fst i) (w.fst i) + 2 * ⟪u.snd, w.snd⟫
theorem fieldPairing_comm (t : GaugeFactor 2 2 → ℝ) (u w : FieldSpace) : fieldPairing t u w = fieldPairing t w u := by
  simp only [fieldPairing, real_inner_comm, couplingWeightedInner_comm t (u.fst _)]
theorem fieldPairing_zero_right (t : GaugeFactor 2 2 → ℝ) (u : FieldSpace) : fieldPairing t u 0 = 0 := by
  simp [fieldPairing, couplingWeightedInner_zero_right]
theorem continuousOn_fieldPairing (t : GaugeFactor 2 2 → ℝ) {f g : ℂ → FieldSpace} {s : Set ℂ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => fieldPairing t (f x) (g x)) s := by
  have h1 : ∀ i, ContinuousOn (fun x => (f x).fst i) s := fun i => ((connectionComponent i).continuous.comp_continuousOn hf)
  have h2 : ∀ i, ContinuousOn (fun x => (g x).fst i) s := fun i => ((connectionComponent i).continuous.comp_continuousOn hg)
  have h3 : ContinuousOn (fun x => (f x).snd) s := spinorComponent.continuous.comp_continuousOn hf
  have h4 : ContinuousOn (fun x => (g x).snd) s := spinorComponent.continuous.comp_continuousOn hg
  exact (continuousOn_finsetSum _ fun i _ => continuousOn_couplingWeightedInner t (h1 i) (h2 i)).add
    (continuousOn_const.mul (h3.inner h4))

def smoothTransitionBetween (a b r : ℝ) : ℝ := Real.smoothTransition ((r - a) / (b - a))
theorem contDiff_smoothTransitionBetween (a b : ℝ) : ContDiff ℝ ∞ (smoothTransitionBetween a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
theorem smoothTransitionBetween_eq_zero_of_le {a b r : ℝ} (hab : a < b) (hr : r ≤ a) : smoothTransitionBetween a b r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
theorem smoothTransitionBetween_eq_one_of_le {a b r : ℝ} (hab : a < b) (hr : b ≤ r) : smoothTransitionBetween a b r = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
theorem monotone_smoothTransitionBetween {a b : ℝ} (hab : a < b) : Monotone (smoothTransitionBetween a b) := fun x y hxy =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
theorem deriv_smoothTransitionBetween_nonneg {a b : ℝ} (hab : a < b) (r : ℝ) : 0 ≤ deriv (smoothTransitionBetween a b) r := (monotone_smoothTransitionBetween hab).deriv_nonneg
theorem deriv_smoothTransitionBetween_eq_zero {a b r : ℝ} (hab : a < b) (hr : r < a ∨ b < r) : deriv (smoothTransitionBetween a b) r = 0 := by
  rcases hr with hr | hr
  · have : smoothTransitionBetween a b =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds hr).mono fun x hx => smoothTransitionBetween_eq_zero_of_le hab hx.le
    rw [this.deriv_eq, deriv_const]
  · have : smoothTransitionBetween a b =ᶠ[𝓝 r] fun _ => (1 : ℝ) :=
      (eventually_gt_nhds hr).mono fun x hx => smoothTransitionBetween_eq_one_of_le hab hx.le
    rw [this.deriv_eq, deriv_const]
theorem integral_deriv_smoothTransitionBetween_eq_one {a b c : ℝ} (hab : a < b) (h0 : 0 ≤ a) (hc : b ≤ c) :
    ∫ r in Ioo 0 c, deriv (smoothTransitionBetween a b) r = 1 := by
  have hd : ∀ x, DifferentiableAt ℝ (smoothTransitionBetween a b) x := fun x => ((contDiff_smoothTransitionBetween a b).differentiable (by simp)) x
  have hc' : Continuous (deriv (smoothTransitionBetween a b)) := (contDiff_smoothTransitionBetween a b).continuous_deriv (by simp)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc'.intervalIntegrable _ _),
    smoothTransitionBetween_eq_one_of_le hab hc, smoothTransitionBetween_eq_zero_of_le hab h0]
  ring

theorem fderiv_comp_norm_apply {B : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0) (hB : DifferentiableAt ℝ B ‖z‖) (v : ℂ) :
    fderiv ℝ (fun w : ℂ => B ‖w‖) z v = deriv B ‖z‖ / ‖z‖ * (z.re * v.re + z.im * v.im) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : HasFDerivAt (fun w : ℂ => √(‖w‖ ^ 2)) ((1 / (2 * √(‖z‖ ^ 2))) • (2 • innerSL ℝ z)) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (by positivity)
  have h2 : (fun w : ℂ => √(‖w‖ ^ 2)) = fun w => ‖w‖ := funext fun w => Real.sqrt_sq (norm_nonneg w)
  rw [h2, Real.sqrt_sq hn.le] at h1
  have h3 := hB.hasDerivAt.comp_hasFDerivAt z h1
  rw [show (fun w : ℂ => B ‖w‖) = B ∘ norm from rfl, h3.fderiv]
  have e : inner ℝ z v = z.re * v.re + z.im * v.im := by rw [Complex.inner]; simp; ring
  simp [e]
  field_simp
theorem fderiv_radial_apply_one {B : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0) (hB : DifferentiableAt ℝ B ‖z‖) :
    fderiv ℝ (fun w : ℂ => B ‖w‖) z 1 = deriv B ‖z‖ / ‖z‖ * z.re := by
  rw [fderiv_comp_norm_apply hz hB]; simp
theorem fderiv_radial_apply_I {B : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0) (hB : DifferentiableAt ℝ B ‖z‖) :
    fderiv ℝ (fun w : ℂ => B ‖w‖) z Complex.I = deriv B ‖z‖ / ‖z‖ * z.im := by
  rw [fderiv_comp_norm_apply hz hB]; simp
theorem contDiffOn_comp_norm {B : ℝ → ℝ} (hB : ContDiff ℝ ∞ B) : ContDiffOn ℝ ∞ (fun w : ℂ => B ‖w‖) originComplement :=
  fun z hz => (hB.contDiffAt.comp z (contDiffAt_norm ℝ hz)).contDiffWithinAt

theorem one_eq_smul_add_smul_I_mul {z : ℂ} (hz : z ≠ 0) :
    (1 : ℂ) = (z.re / ‖z‖ ^ 2) • z + (-(z.im / ‖z‖ ^ 2)) • (Complex.I * z) := by
  have h : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn : z.re ^ 2 + z.im ^ 2 ≠ 0 := by rw [← h]; positivity
  rw [h]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.smul_re, Complex.smul_im, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, smul_eq_mul] <;> field_simp <;> ring
theorem complexI_eq_smul_add_smul_I_mul {z : ℂ} (hz : z ≠ 0) :
    Complex.I = (z.im / ‖z‖ ^ 2) • z + (z.re / ‖z‖ ^ 2) • (Complex.I * z) := by
  have h : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn : z.re ^ 2 + z.im ^ 2 ≠ 0 := by rw [← h]; positivity
  rw [h]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.smul_re, Complex.smul_im, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, smul_eq_mul] <;> field_simp <;> ring
theorem eq_re_smul_one_add_im_smul_I (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
  apply Complex.ext <;> simp

theorem ae_ne_zero : ∀ᵐ z : ℂ, z ≠ 0 := by
  rw [ae_iff]; simp
theorem slowWeight_le [Fact ScaleFunctionsProperties] (z : ℂ) : slowWeight z ≤ 1 + ‖z‖ + |Real.log ‖z‖| := by
  obtain ⟨-, hc, -⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨h0, h1, -⟩ := hc z
  have hs : √(1 + ‖z‖ ^ 2) ≤ 1 + ‖z‖ := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg z]
  have hl : -(diskCutoff z * Real.log ‖z‖) ≤ |Real.log ‖z‖| := by
    have := abs_mul (diskCutoff z) (Real.log ‖z‖)
    rw [abs_of_nonneg h0] at this
    nlinarith [neg_abs_le (diskCutoff z * Real.log ‖z‖), abs_nonneg (Real.log ‖z‖)]
  simp only [slowWeight]; linarith
theorem abs_log_le_of_le_of_le {a b r : ℝ} (ha : 0 < a) (h1 : a ≤ r) (h2 : r ≤ b) :
    |Real.log r| ≤ |Real.log a| + |Real.log b| := by
  rcases le_total r 1 with h | h
  · have e1 : Real.log r ≤ 0 := Real.log_nonpos (by linarith) h
    have e2 : Real.log a ≤ Real.log r := Real.log_le_log ha h1
    have e3 : Real.log a ≤ 0 := by linarith
    rw [abs_of_nonpos e1, abs_of_nonpos e3]; linarith [abs_nonneg (Real.log b)]
  · have e1 : 0 ≤ Real.log r := Real.log_nonneg h
    have e2 : Real.log r ≤ Real.log b := Real.log_le_log (by linarith) h2
    rw [abs_of_nonneg e1, abs_of_nonneg (by linarith : 0 ≤ Real.log b)]; linarith [abs_nonneg (Real.log a)]
theorem isRapidlyDecaying_of_eq_zero_outside_annulus [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) {a b : ℝ} (ha : 0 < a)
    (h : ∀ z ∈ originComplement, ‖z‖ < a ∨ b < ‖z‖ → f z = 0) : IsRapidlyDecaying f := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) A A A
  refine h8 f (1 + b + |Real.log a| + |Real.log b|) hf fun z hz hR => h z hz ?_
  by_contra hc
  push_neg at hc
  have := slowWeight_le z
  have := abs_log_le_of_le_of_le ha hc.1 hc.2
  linarith
theorem integrableOn_closedBall_of_eq_zero_near_zero {f : ℂ → ℝ} (hf : ContinuousOn f originComplement) {a : ℝ} (ha : 0 < a)
    (h : ∀ z ∈ originComplement, ‖z‖ < a → f z = 0) (b : ℝ) : IntegrableOn f (Metric.closedBall 0 b) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) b \ Metric.ball 0 a) :=
    (isCompact_closedBall 0 b).diff Metric.isOpen_ball
  have hKO : Metric.closedBall (0 : ℂ) b \ Metric.ball 0 a ⊆ originComplement := fun z hz => by
    have : a ≤ ‖z‖ := by simpa using hz.2
    show z ≠ 0
    rintro rfl; simp at this; linarith
  refine ((hf.mono hKO).integrableOn_compact hK).of_ae_sdiff_eq_zero
    measurableSet_closedBall.nullMeasurableSet ?_
  filter_upwards [ae_ne_zero] with z hz0 hz
  have : z ∈ Metric.ball (0 : ℂ) a := by
    by_contra hc; exact hz.2 ⟨hz.1, hc⟩
  exact h z hz0 (by simpa using this)
theorem integrable_of_eq_zero_outside_annulus {f : ℂ → ℝ} (hf : ContinuousOn f originComplement) {a b : ℝ} (ha : 0 < a)
    (h : ∀ z ∈ originComplement, ‖z‖ < a ∨ b < ‖z‖ → f z = 0) : Integrable f := by
  refine (integrableOn_closedBall_of_eq_zero_near_zero hf ha (fun z hz h' => h z hz (Or.inl h')) b).integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [ae_ne_zero] with z hz0 hz
  exact h z hz0 (Or.inr (by simpa using hz))

end CircleFluxIntegral
end MonopoleEquations
