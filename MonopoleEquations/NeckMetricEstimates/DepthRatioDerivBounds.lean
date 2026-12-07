import MonopoleEquations.NeckMetricEstimates.ScaledBlendedMetricDecomposition
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledChartComparisonBounds
open HolomorphicMapRealForm BubbleGluing

section
variable {ι E X Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem hasUniformDerivBounds_bilinear_apply {k : ℕ} {S : ι → Set E} {g : ι → E → X} {h : ι → E → Y} (L : X →L[ℝ] Y →L[ℝ] Z)
    (hg : HasUniformDerivBounds k S 1 g) (hh : HasUniformDerivBounds k S 1 h) : HasUniformDerivBounds k S 1 (fun i x => L (g i x) (h i x)) :=
  (HasUniformDerivBounds.bilinear L hg hh).mono 1 k S le_rfl (fun _ => subset_rfl) ⟨1, zero_le_one, fun i _ => by simp⟩

theorem hasUniformDerivBounds_of_le_order {k k' : ℕ} {S : ι → Set E} {g : ι → E → X} (h : HasUniformDerivBounds k S 1 g) (hk : k' ≤ k) : HasUniformDerivBounds k' S 1 g :=
  h.mono 1 k' S hk (fun _ => subset_rfl) ⟨1, zero_le_one, fun _ _ => by simp⟩

theorem hasUniformDerivBounds_comp_snd {k : ℕ} {S : ι → Set (ℝ × RealFourSpace)} {T : ι → Set RealFourSpace} {g : ι → RealFourSpace → X} (hg : HasUniformDerivBounds (k + 1) T 1 g)
    (hST : ∀ i, MapsTo Prod.snd (S i) (T i)) : HasUniformDerivBounds (k + 1) S 1 (fun i w => g i w.2) := by
  have hd : HasUniformDerivBounds k S 1 (fun _ : ι => fderiv ℝ (Prod.snd : ℝ × RealFourSpace → RealFourSpace)) := by
    have e : (fun _ : ι => fderiv ℝ (Prod.snd : ℝ × RealFourSpace → RealFourSpace)) = fun _ _ => ContinuousLinearMap.snd ℝ ℝ RealFourSpace := by
      funext i x; exact fderiv_snd
    rw [e]; exact HasUniformDerivBounds.const k S 1 _ ⟨‖ContinuousLinearMap.snd ℝ ℝ RealFourSpace‖, fun i => by simp⟩ (fun _ => zero_le_one)
  exact (uniformDerivBoundsClosedUnderComp_holds k S 1).1 T g (fun _ => Prod.snd) hg hST
    (fun i x _ => IsSmoothNearCalculus.isSmoothNear_of_contDiff contDiff_snd x) hd

theorem hasUniformDerivBounds_const_one (k : ℕ) (S : ι → Set E) : HasUniformDerivBounds k S 1 (fun _ _ => (1 : ℝ)) :=
  HasUniformDerivBounds.const k S 1 (fun _ => (1 : ℝ)) ⟨1, fun i => by simp⟩ (fun _ => zero_le_one)
end

variable {κ A CB r : ℝ}

theorem isAdmissibleHeightDepth_chartMap_of_mem_ball (hS : UniformScaledChartBounds κ A CB r) (I : AdmissibleChart κ A CB r) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    I.1.bubblingData.IsAdmissibleHeightDepth I.1.exponent (BubblingData.height (I.1.chartMap ξ)) (I.1.bubblingData.baseDepth (I.1.chartMap ξ)) := by
  have h := (((hS.1 I).2.2.2.2 ξ hξ).2.2.2.1 I.1.initialParameter I.2.time_mem_window).2.2.2
  rw [show BubblingData.height (I.1.chartMap ξ) = BubblingData.height (I.1.localChart ξ) from height_baseMapLift _ _,
    show I.1.bubblingData.baseDepth (I.1.chartMap ξ) = ScaledCuspChart.baseChartDepth I.1 (I.1.localChart ξ) from ScaledCuspChart.baseDepth_baseMapLift _ _]
  exact h

theorem isAdmissibleHeightDepth_center (hS : UniformScaledChartBounds κ A CB r) (I : AdmissibleChart κ A CB r) :
    I.1.bubblingData.IsAdmissibleHeightDepth I.1.exponent (BubblingData.height I.1.center) (I.1.bubblingData.baseDepth I.1.center) := by
  have h := isAdmissibleHeightDepth_chartMap_of_mem_ball hS I (mem_ball_self one_pos)
  rwa [(hS.1 I).1] at h

theorem widthAt_pos (I : AdmissibleChart κ A CB r) (x : RealFourSpace) : 0 < I.1.bubblingData.widthAt I.1.exponent x := ScaledCuspChart.widthOfDepth_pos I.1 I.2.numericalHypotheses_and_params_eq.1 _ _

theorem logScales_zero_one_three_eq (I : AdmissibleChart κ A CB r) (x : RealFourSpace) : I.1.bubblingData.logScales I.1.exponent 0 x = Real.log (BubblingData.height x) ∧
    I.1.bubblingData.logScales I.1.exponent 1 x = Real.log (I.1.bubblingData.constants.lengthOffset + I.1.bubblingData.baseDepth x) ∧
    I.1.bubblingData.logScales I.1.exponent 3 x = Real.log (I.1.bubblingData.widthAt I.1.exponent x) := by
  simp [BubblingData.logScales]

theorem hasUniformDerivBounds_depth_ratios (hS : UniformScaledChartBounds κ A CB r) (hP : ProfileJetBounds) :
    HasUniformDerivBounds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1
      (fun I ξ => BubblingData.height (I.1.chartMap ξ) / I.1.bubblingData.widthAt I.1.exponent (I.1.chartMap ξ)) ∧
    HasUniformDerivBounds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1
      (fun I ξ => (I.1.bubblingData.constants.lengthOffset + I.1.bubblingData.baseDepth (I.1.chartMap ξ)) / (2 * I.1.bubblingData.widthAt I.1.exponent (I.1.chartMap ξ))) := by
  have hLam := hS.2.1
  have hexp := fun a b => (uniformDerivBoundsSpecialFunctions_holds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1 1 one_pos).2.1 _
    ((hLam a).sub (hLam b))
  have hA : ∀ I : AdmissibleChart κ A CB r, 1 ≤ I.1.bubblingData.constants.lengthOffset := fun I => I.2.numericalHypotheses_and_params_eq.1.1
  have hx0 : ∀ I : AdmissibleChart κ A CB r, 1 < BubblingData.height I.1.center ∧ 0 ≤ I.1.bubblingData.baseDepth I.1.center ∧
      BubblingData.height I.1.center + I.1.bubblingData.baseDepth I.1.center / 2 < 3 / 5 * I.1.bubblingData.widthAt I.1.exponent I.1.center ∧
      I.1.bubblingData.constants.lengthOffset ≤ I.1.bubblingData.widthAt I.1.exponent I.1.center / 2 := by
    intro I
    have h := isAdmissibleHeightDepth_center hS I
    have hML := (hP.1 I.1.bubblingData I.2.numericalHypotheses_and_params_eq.1 I.1.exponent _ _ h).2.2.1
    have hL : 0 < I.1.bubblingData.gluing.depth := by
      by_contra hh
      have h0 : √I.1.bubblingData.gluing.depth = 0 := Real.sqrt_eq_zero'.2 (le_of_not_gt hh)
      have := I.2.numericalHypotheses_and_params_eq.1.2.2.2.2; rw [h0, mul_zero] at this; norm_num at this
    refine ⟨h.1, h.2.1, h.2.2.2, ?_⟩
    unfold BubblingData.fullWidth at hML
    show I.1.bubblingData.constants.lengthOffset ≤ I.1.bubblingData.widthOfDepth I.1.exponent (I.1.bubblingData.baseDepth I.1.center) / 2
    linarith
  constructor
  · have h2 := ((hexp 0 3).smul (fun I : AdmissibleChart κ A CB r => BubblingData.height I.1.center / I.1.bubblingData.widthAt I.1.exponent I.1.center)).mono 1 14 _ le_rfl
      (fun _ => subset_rfl) ⟨1, zero_le_one, fun I _ => ?_⟩
    · refine h2.congr_eventuallyEq fun I ξ hξ => ?_
      filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
      have hr := isAdmissibleHeightDepth_chartMap_of_mem_ball hS I hy
      obtain ⟨l0, -, l3⟩ := logScales_zero_one_three_eq I (I.1.chartMap y)
      obtain ⟨m0, -, m3⟩ := logScales_zero_one_three_eq I I.1.center
      have hM := widthAt_pos I (I.1.chartMap y); have hM0 := widthAt_pos I I.1.center
      have ha := hr.1; have ha0 := (hx0 I).1
      simp only [l0, l3, m0, m3, smul_eq_mul]
      rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith),
        Real.exp_log hM, Real.exp_log hM0]
      field_simp
    · obtain ⟨ha0, hb0, hlt, -⟩ := hx0 I
      have hM0 := widthAt_pos I I.1.center
      simp only [Pi.one_apply, mul_one]
      rw [abs_of_pos (by positivity), div_le_one hM0]; linarith
  · have h2 := ((hexp 1 3).smul (fun I : AdmissibleChart κ A CB r =>
        (I.1.bubblingData.constants.lengthOffset + I.1.bubblingData.baseDepth I.1.center) / (2 * I.1.bubblingData.widthAt I.1.exponent I.1.center))).mono 1 14 _ le_rfl
      (fun _ => subset_rfl) ⟨1, zero_le_one, fun I _ => ?_⟩
    · refine h2.congr_eventuallyEq fun I ξ hξ => ?_
      filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
      have hr := isAdmissibleHeightDepth_chartMap_of_mem_ball hS I hy
      obtain ⟨-, l1, l3⟩ := logScales_zero_one_three_eq I (I.1.chartMap y)
      obtain ⟨-, m1, m3⟩ := logScales_zero_one_three_eq I I.1.center
      have hM := widthAt_pos I (I.1.chartMap y); have hM0 := widthAt_pos I I.1.center
      have hb := hr.2.1; have hb0 := (hx0 I).2.1; have hA' := hA I
      simp only [l1, l3, m1, m3, smul_eq_mul]
      rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith),
        Real.exp_log hM, Real.exp_log hM0]
      field_simp
    · obtain ⟨ha0, hb0, hlt, hAM⟩ := hx0 I
      have hM0 := widthAt_pos I I.1.center
      have hA' := hA I
      simp only [Pi.one_apply, mul_one]
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith

end ScaledChartComparisonBounds
end MonopoleEquations
