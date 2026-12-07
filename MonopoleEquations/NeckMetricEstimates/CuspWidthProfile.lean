import MonopoleEquations.NeckMetricEstimates.SincSelfInteractionBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.CuspRegionPositivity
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem smoothStep_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
theorem smoothStep_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h

section
variable (K : BubblingData)

theorem depth_bounds_of_numericalHypotheses (h : K.NumericalHypotheses) : 10 ^ 8 ≤ √K.gluing.depth ∧ 10 ^ 16 ≤ K.gluing.depth ∧ 100 * √K.gluing.depth ≤ K.kappa * K.gluing.depth := by
  obtain ⟨hA, hk0, hk1, h4, h5⟩ := h
  have s : 10 ^ 8 ≤ √K.gluing.depth := by
    by_contra hc; push Not at hc
    have := Real.sqrt_nonneg K.gluing.depth
    nlinarith
  have hL : 0 < K.gluing.depth := Real.sqrt_pos.mp (by linarith)
  have e : K.gluing.depth = √K.gluing.depth * √K.gluing.depth := (Real.mul_self_sqrt hL.le).symm
  refine ⟨s, ?_, ?_⟩
  · rw [e]; nlinarith
  · have e2 : K.kappa * K.gluing.depth = K.kappa * √K.gluing.depth * √K.gluing.depth := by rw [mul_assoc, Real.mul_self_sqrt hL.le]
    rw [e2]; nlinarith [Real.sqrt_nonneg K.gluing.depth]

theorem two_mul_depth_add_two_le_fullWidth (h : K.NumericalHypotheses) : 2 * K.gluing.depth + 2 ≤ K.fullWidth := by
  have := h.1; unfold BubblingData.fullWidth; linarith

theorem smoothStep_nonneg_and_le_one (x : ℝ) : 0 ≤ smoothStep x ∧ smoothStep x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

theorem fullWidth_le_widthOfDepth (h : K.NumericalHypotheses) (p b : ℝ) : K.fullWidth ≤ K.widthOfDepth p b := by
  have hL := (depth_bounds_of_numericalHypotheses K h).2.1
  have hML : 0 < K.fullWidth := by have := two_mul_depth_add_two_le_fullWidth K h; linarith
  have hlog : 0 ≤ Real.log K.gluing.depth := Real.log_nonneg (by linarith)
  have e : 0 ≤ K.widthExponent p * smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2)) := by
    unfold BubblingData.widthExponent
    exact mul_nonneg (mul_nonneg (by linarith) (smoothStep_nonneg_and_le_one p).1) (smoothStep_nonneg_and_le_one _).1
  unfold BubblingData.widthOfDepth
  have := Real.one_le_exp e
  nlinarith

theorem widthOfDepth_pos (h : K.NumericalHypotheses) (p b : ℝ) : 0 < K.widthOfDepth p b := by
  have := fullWidth_le_widthOfDepth K h p b; have := two_mul_depth_add_two_le_fullWidth K h; have := (depth_bounds_of_numericalHypotheses K h).2.1; linarith

theorem widthOfDepth_of_nonpos (p b : ℝ) (hp : p ≤ 0) : K.widthOfDepth p b = K.fullWidth := by
  unfold BubblingData.widthOfDepth BubblingData.widthExponent; rw [smoothStep_of_nonpos hp]; simp

theorem widthOfDepth_eq_fullWidth_of_le (h : K.NumericalHypotheses) (p b : ℝ) (hb : K.kappa * K.gluing.depth ≤ K.constants.lengthOffset + b) : K.widthOfDepth p b = K.fullWidth := by
  have hL := (depth_bounds_of_numericalHypotheses K h).2.1
  have hk := h.2.1
  have hkL : 0 < K.kappa * K.gluing.depth := by positivity
  have h1 : Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) ≤ 0 :=
    Real.log_nonpos (div_nonneg hkL.le (by linarith)) ((div_le_one (by linarith)).mpr hb)
  have h2 : 0 < Real.log K.gluing.depth / 2 := by have := Real.log_pos (by linarith : (1:ℝ) < K.gluing.depth); linarith
  unfold BubblingData.widthOfDepth
  rw [smoothStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg h1 h2.le)]; simp

theorem one_le_log_div_half_log_depth_of_le_sqrt (h : K.NumericalHypotheses) (b : ℝ) (hb0 : 0 < K.constants.lengthOffset + b) (hb : K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth) :
    1 ≤ Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2) := by
  obtain ⟨s, hL, -⟩ := depth_bounds_of_numericalHypotheses K h
  have hk := h.2.1
  have hL0 : 0 < K.gluing.depth := by linarith
  have hlog : 0 < Real.log K.gluing.depth := Real.log_pos (by linarith)
  have e : Real.log K.gluing.depth / 2 = Real.log (√K.gluing.depth) := by rw [Real.log_sqrt hL0.le]
  rw [le_div_iff₀ (by positivity), one_mul, e]
  apply Real.log_le_log (by positivity)
  rw [le_div_iff₀ hb0]
  have : K.kappa * K.gluing.depth = K.kappa * √K.gluing.depth * √K.gluing.depth := by rw [mul_assoc, Real.mul_self_sqrt hL0.le]
  rw [this]; nlinarith [Real.sqrt_nonneg K.gluing.depth]

theorem widthOfDepth_eq_widthOfDepth_zero_of_le_sqrt (h : K.NumericalHypotheses) (p b : ℝ) (hb0 : 0 < K.constants.lengthOffset + b) (hb : K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth) :
    K.widthOfDepth p b = K.widthOfDepth p 0 := by
  have hA := h.1
  have h0 : K.constants.lengthOffset + 0 ≤ K.kappa * √K.gluing.depth := by have := h.2.2.2.1; linarith
  unfold BubblingData.widthOfDepth
  rw [smoothStep_of_one_le (one_le_log_div_half_log_depth_of_le_sqrt K h b hb0 hb), smoothStep_of_one_le (one_le_log_div_half_log_depth_of_le_sqrt K h 0 (by linarith) h0)]

theorem deriv_eq_zero_of_eventually_eq_nhdsWithin_Ici (f : ℝ → ℝ) (b : ℝ) (hf : DifferentiableAt ℝ f b)
    (h : ∀ᶠ b' in 𝓝[≥] b, f b' = f b) : deriv f b = 0 := by
  have h1 : HasDerivWithinAt f (deriv f b) (Ici b) b := hf.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Ici b) b := (hasDerivWithinAt_const b _ (f b)).congr_of_eventuallyEq h rfl
  exact (uniqueDiffWithinAt_Ici b).eq_deriv _ h1 h2

theorem deriv_eq_zero_of_eventually_eq_nhdsWithin_Iic (f : ℝ → ℝ) (b : ℝ) (hf : DifferentiableAt ℝ f b)
    (h : ∀ᶠ b' in 𝓝[≤] b, f b' = f b) : deriv f b = 0 := by
  have h1 : HasDerivWithinAt f (deriv f b) (Iic b) b := hf.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Iic b) b := (hasDerivWithinAt_const b _ (f b)).congr_of_eventuallyEq h rfl
  exact (uniqueDiffWithinAt_Iic b).eq_deriv _ h1 h2

theorem widthCutoff_mul_deriv_widthOfDepth_eq_zero (h : K.NumericalHypotheses) (p : ℝ) (x : RealFourSpace) (hRg : K.IsAdmissibleHeightDepth p (BubblingData.height x) (K.baseDepth x))
    (hd : DifferentiableAt ℝ (fun b' => K.widthOfDepth p b') (K.baseDepth x))
    (hc : p ≤ 0 ∨ K.constants.lengthOffset + K.baseDepth x ≤ K.kappa * √K.gluing.depth ∨ K.kappa * K.gluing.depth ≤ K.constants.lengthOffset + K.baseDepth x ∨
      BubblingData.height x ≤ 2 * K.kappa * K.widthOfDepth p (K.baseDepth x)) :
    K.widthCutoff p x * deriv (fun b' => K.widthOfDepth p b') (K.baseDepth x) = 0 := by
  have hA := h.1
  have hb0 := hRg.2.1
  rcases hc with hc | hc | hc | hc
  · have : (fun b' => K.widthOfDepth p b') = fun _ => K.fullWidth := funext fun b' => widthOfDepth_of_nonpos K p b' hc
    rw [this, deriv_const, mul_zero]
  · rw [deriv_eq_zero_of_eventually_eq_nhdsWithin_Iic _ _ hd, mul_zero]
    have ho : Ioi (-K.constants.lengthOffset) ∈ 𝓝 (K.baseDepth x) := Ioi_mem_nhds (by linarith)
    filter_upwards [nhdsWithin_le_nhds ho, self_mem_nhdsWithin] with b' h1 h2
    simp only [mem_Ioi, mem_Iic] at h1 h2
    rw [widthOfDepth_eq_widthOfDepth_zero_of_le_sqrt K h p b' (by linarith) (by linarith), widthOfDepth_eq_widthOfDepth_zero_of_le_sqrt K h p _ (by linarith) hc]
  · rw [deriv_eq_zero_of_eventually_eq_nhdsWithin_Ici _ _ hd, mul_zero]
    filter_upwards [self_mem_nhdsWithin] with b' h2
    simp at h2
    rw [widthOfDepth_eq_fullWidth_of_le K h p b' (by linarith), widthOfDepth_eq_fullWidth_of_le K h p _ hc]
  · have hL := (depth_bounds_of_numericalHypotheses K h).2.1
    have hM := fullWidth_le_widthOfDepth K h p (K.baseDepth x); have hML := two_mul_depth_add_two_le_fullWidth K h
    have hMp := widthOfDepth_pos K h p (K.baseDepth x)
    have hk1 := h.2.2.1
    have hbL := hRg.2.2.1
    have : 5 * (K.shiftedHeight x / K.widthAt p x) - 2 ≤ 0 := by
      unfold BubblingData.shiftedHeight BubblingData.widthAt
      rw [sub_nonpos, ← le_div_iff₀' (by norm_num), div_le_iff₀ hMp]
      nlinarith
    unfold BubblingData.widthCutoff; rw [smoothStep_of_nonpos this, zero_mul]
end
end MonopoleEquations.CuspRegionPositivity
