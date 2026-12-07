import MonopoleEquations.NeckMetricEstimates.UnscaledChartSmoothStep
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ChartRescaling
open MonopoleEquations.BubbleGluing IsSmoothNearCalculus UniformDerivBoundsComposition

theorem norm_fderiv_le_of_norm_iteratedFDeriv_one_le {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : E → B} {x : E} {C : ℝ} (h : ‖iteratedFDeriv ℝ 1 F x‖ ≤ C) : ‖fderiv ℝ F x‖ ≤ C := by
  have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := F) (x := x) (n := 0)
  rw [norm_iteratedFDeriv_zero] at h1
  rw [h1]; exact h

theorem norm_sub_le_of_norm_fderiv_le_on_ball {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : E → B} {C R : ℝ} (hd : ∀ y ∈ ball (0 : E) R, DifferentiableAt ℝ f y)
    (hb : ∀ y ∈ ball (0 : E) R, ‖fderiv ℝ f y‖ ≤ C) {η : E} (hη : η ∈ ball (0 : E) R) :
    ‖f η - f 0‖ ≤ C * ‖η‖ := by
  have hR : (0 : E) ∈ ball (0 : E) R := mem_ball_self (pos_of_mem_ball hη)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le hd hb (convex_ball 0 R) hR hη
  simpa using this

theorem differentiableAt_slice_and_norm_fderiv_le {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {F : ℝ × ℂ → B} {σ : ℝ} {y : ℂ} {C : ℝ}
    (hF : DifferentiableAt ℝ F (σ, y)) (hC : ‖fderiv ℝ F (σ, y)‖ ≤ C) :
    DifferentiableAt ℝ (fun y => F (σ, y)) y ∧ ‖fderiv ℝ (fun y => F (σ, y)) y‖ ≤ C := by
  have h : HasFDerivAt (fun y => F (σ, y)) (fderiv ℝ F (σ, y) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ) y :=
    hF.hasFDerivAt.comp y (hasFDerivAt_prodMk_right σ y)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have : ‖ContinuousLinearMap.inr ℝ ℝ ℂ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp [Prod.norm_def])
  nlinarith [norm_nonneg (fderiv ℝ F (σ, y))]

theorem fullWidth_pos (K : BubblingData) (hL : 0 < K.gluing.depth) (hA : 0 < K.constants.lengthOffset) : 0 < K.fullWidth := by unfold BubblingData.fullWidth; linarith

theorem log_widthOfDepth_eq (K : BubblingData) (p b : ℝ) (hML : 0 < K.fullWidth) : Real.log (K.widthOfDepth p b) = Real.log K.fullWidth +
    K.widthExponent p * smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2)) := by
  rw [BubblingData.widthOfDepth, Real.log_mul hML.ne' (Real.exp_pos _).ne', Real.log_exp]

theorem widthExponent_nonneg_and_le (K : BubblingData) (p : ℝ) (hL : 1 ≤ K.gluing.depth) : 0 ≤ K.widthExponent p ∧ K.widthExponent p ≤ 3 * Real.log K.gluing.depth := by
  have h0 := Real.log_nonneg hL
  have h1 := Real.smoothTransition.nonneg p
  have h2 := Real.smoothTransition.le_one p
  unfold BubblingData.widthExponent
  constructor <;> nlinarith

theorem widthOfDepth_pos (K : BubblingData) (p b : ℝ) (hML : 0 < K.fullWidth) : 0 < K.widthOfDepth p b := by
  unfold BubblingData.widthOfDepth; positivity

theorem fullWidth_le_widthOfDepth (K : BubblingData) (p b : ℝ) (hML : 0 < K.fullWidth) (hL : 1 ≤ K.gluing.depth) : K.fullWidth ≤ K.widthOfDepth p b := by
  unfold BubblingData.widthOfDepth
  have h1 := (widthExponent_nonneg_and_le K p hL).1
  have h2 := Real.smoothTransition.nonneg (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2))
  have : 1 ≤ Real.exp (K.widthExponent p * smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2))) :=
    Real.one_le_exp (mul_nonneg h1 h2)
  nlinarith

theorem abs_log_widthOfDepth_sub_le (K : BubblingData) (p b b' : ℝ) (hL : 1 < K.gluing.depth) (hκ : 0 < K.kappa) (hb : 0 < K.constants.lengthOffset + b)
    (hb' : 0 < K.constants.lengthOffset + b') (hML : 0 < K.fullWidth) :
    |Real.log (K.widthOfDepth p b) - Real.log (K.widthOfDepth p b')| ≤
      6 * smoothStepDiffQuotientBound * |Real.log (K.constants.lengthOffset + b) - Real.log (K.constants.lengthOffset + b')| := by
  rw [log_widthOfDepth_eq K p b hML, log_widthOfDepth_eq K p b' hML]
  have hlL : 0 < Real.log K.gluing.depth := Real.log_pos hL
  have hκL : K.kappa * K.gluing.depth ≠ 0 := by positivity
  have hu : Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2) -
      Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b')) / (Real.log K.gluing.depth / 2) =
      -(Real.log (K.constants.lengthOffset + b) - Real.log (K.constants.lengthOffset + b')) * (2 / Real.log K.gluing.depth) := by
    rw [Real.log_div hκL hb.ne', Real.log_div hκL hb'.ne']
    field_simp
    ring
  set d := Real.log (K.constants.lengthOffset + b) - Real.log (K.constants.lengthOffset + b')
  have hs := abs_smoothStep_sub_le (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2))
    (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b')) / (Real.log K.gluing.depth / 2))
  rw [hu, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.log K.gluing.depth)] at hs
  obtain ⟨hy0, hy1⟩ := widthExponent_nonneg_and_le K p hL.le
  have e : Real.log K.fullWidth + K.widthExponent p * smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2)) -
      (Real.log K.fullWidth + K.widthExponent p * smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b')) / (Real.log K.gluing.depth / 2))) =
      K.widthExponent p * (smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2)) -
        smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b')) / (Real.log K.gluing.depth / 2))) := by ring
  rw [e, abs_mul, abs_of_nonneg hy0]
  have hLs := smoothStepDiffQuotientBound_nonneg
  calc _ ≤ (3 * Real.log K.gluing.depth) * (smoothStepDiffQuotientBound * (|d| * (2 / Real.log K.gluing.depth))) :=
        mul_le_mul hy1 hs (abs_nonneg _) (by positivity)
    _ = 6 * smoothStepDiffQuotientBound * |d| := by field_simp; ring

end MonopoleEquations.ChartRescaling
