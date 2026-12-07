import MonopoleEquations.ControlledCharts.ScaledChartCorrectionInverse
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma norm_iteratedFDeriv_exp (i : ℕ) (z : ℝ) : ‖iteratedFDeriv ℝ i Real.exp z‖ = Real.exp z := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]

def smoothStepDerivBound : ℝ := (exists_norm_iteratedFDeriv_smoothStep_le 12).choose
lemma norm_iteratedFDeriv_smoothStep_le : 0 ≤ smoothStepDerivBound ∧ ∀ i ≤ 12, ∀ x : ℝ, ‖iteratedFDeriv ℝ i smoothStep x‖ ≤ smoothStepDerivBound := (exists_norm_iteratedFDeriv_smoothStep_le 12).choose_spec

def innerDerivBound (CM : ℝ) : ℝ := 12 ! * 2 ^ 12 * CM
def compositionDerivBound (CM : ℝ) : ℝ := 12 ! * Real.exp CM * (innerDerivBound CM + 1) ^ 12
def switchDerivBound (CM a : ℝ) : ℝ := 12 ! * smoothStepDerivBound * (a * compositionDerivBound CM + 1) ^ 12

lemma isSmoothWithDerivBound_zero_of_eq_zero (f : RealFourSpace → ℝ) (hf : ∀ y ∈ ball (0 : RealFourSpace) 1, f y = 0) : IsSmoothWithDerivBound 12 (ball 0 1) f 0 := by
  intro x hx
  have hev : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hf y hy
  refine ⟨isSmoothNear_of_eventuallyEq hev (Eventually.of_forall fun _ => contDiffAt_const), fun j hj => ?_⟩
  rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

namespace ScaledTubeChartData
variable [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties]
variable {c : ConstantChoice} {L : ℝ} {D : TubeFace} {p : ComplexTwoSpace} {α β : ℝ} {G PhE : RealFourSpace → RealFourSpace} {εG CM : ℝ}

lemma one_le_lengthOffset_add_tubeLogWeight (h : ScaledTubeChartData c L D p α β G PhE εG CM) : 1 ≤ c.lengthOffset + tubeLogWeight c.initialDepth D p := by
  have := (h.complexSecondDeriv_coercive_and_mem_deepLocus 0 (mem_ball_self (by norm_num))).2.2.2.1
  rw [realFourSpaceToComplexPair_zero, scaledExpChart_zero] at this
  linarith [h.one_le_lengthOffset, h.terminalDepth_nonneg]

lemma tubeLogWeight_eq_mul_exp_log_sub (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) = (c.lengthOffset + tubeLogWeight c.initialDepth D p) *
      Real.exp (Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))) - Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D p)) - c.lengthOffset := by
  have ha := h.one_le_lengthOffset_add_tubeLogWeight
  have hq : 0 < c.lengthOffset + tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) := by
    have := (h.complexSecondDeriv_coercive_and_mem_deepLocus _ (h.apply_mem_ball_two hy)).2.2.2.1; linarith [h.one_le_lengthOffset, h.terminalDepth_nonneg]
  rw [Real.exp_sub, Real.exp_log hq, Real.exp_log (by linarith)]
  field_simp
  ring

lemma modelBlendWeight_eq_smoothStep (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    c.modelBlendWeight L D (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) =
      smoothStep (tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) / errorZoneDepth L - 2) := by
  unfold ConstantChoice.modelBlendWeight
  rw [h.realFourSpaceToComplexPair_chart_eq_tubeChart hy, (h.depth_tubeChart _ (h.scaledExpChart_mem_deepLocus hy)).1]

lemma isSmoothWithDerivBound_modelBlendWeight (h : ScaledTubeChartData c L D p α β G PhE εG CM) (hL : 1 ≤ errorZoneDepth L) :
    IsSmoothWithDerivBound 12 (ball 0 1) (fun y => c.modelBlendWeight L D (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y))
      (switchDerivBound CM (c.lengthOffset + tubeLogWeight c.initialDepth D p)) := by
  set a := c.lengthOffset + tubeLogWeight c.initialDepth D p with ha_def
  have ha := h.one_le_lengthOffset_add_tubeLogWeight
  have hCM := h.one_le_bound
  set F : RealFourSpace → ℝ := fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair x))) - Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D p)
  set e : RealFourSpace → ℝ := fun y => Real.exp (F (G y))
  set f1 : RealFourSpace → ℝ := fun y => (a / errorZoneDepth L) * e y - (c.lengthOffset / errorZoneDepth L + 2)
  have hb1 : 0 < errorZoneDepth L := by linarith
  have hev : ∀ y ∈ ball (0 : RealFourSpace) 1, c.modelBlendWeight L D (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) = smoothStep (f1 y) := by
    intro y hy
    rw [h.modelBlendWeight_eq_smoothStep hy, h.tubeLogWeight_eq_mul_exp_log_sub hy]
    congr 1
    simp only [f1, e, F, ha_def]
    field_simp
    ring
  have hFG : ∀ y ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (F ∘ G) y := fun y hy => h.isSmoothNear_comp_correction F (fun z hz => (h.isSmoothWithDerivBound_log_tubeLogWeight z hz).1) hy
  have he : ∀ y ∈ ball (0 : RealFourSpace) 1, ContDiffAt ℝ ∞ e y := fun y hy =>
    Real.contDiff_exp.contDiffAt.comp y (hFG y hy).self_of_nhds
  have hf1 : ∀ y ∈ ball (0 : RealFourSpace) 1, ContDiffAt ℝ ∞ f1 y := fun y hy =>
    (contDiffAt_const.mul (he y hy)).sub contDiffAt_const
  have hK1 : 0 ≤ innerDerivBound CM := by unfold innerDerivBound; positivity
  have heB : ∀ y ∈ ball (0 : RealFourSpace) 1, ∀ n ≤ 12, ‖iteratedFDeriv ℝ n e y‖ ≤ compositionDerivBound CM := by
    intro y hy n hn
    have hFGo : ContDiffOn ℝ ∞ (F ∘ G) (ball 0 1) := fun z hz => (hFG z hz).self_of_nhds.contDiffWithinAt
    have := norm_iteratedFDeriv_comp_le_factorial_mul isOpen_ball isOpen_univ Real.contDiff_exp.contDiffOn hFGo (mapsTo_univ _ _) hy (n := n)
      (C := Real.exp CM) (D := innerDerivBound CM + 1) (fun i hi => ?_) (fun i h1 hi => ?_)
    · calc ‖iteratedFDeriv ℝ n e y‖ ≤ n ! * Real.exp CM * (innerDerivBound CM + 1) ^ n := this
        _ ≤ 12 ! * Real.exp CM * (innerDerivBound CM + 1) ^ 12 := by
          have h1 : (n ! : ℝ) ≤ 12 ! := by exact_mod_cast Nat.factorial_le hn
          have h2 : (innerDerivBound CM + 1) ^ n ≤ (innerDerivBound CM + 1) ^ 12 := pow_le_pow_right₀ (by linarith) hn
          have h3 : 0 < Real.exp CM := Real.exp_pos _
          gcongr
        _ = compositionDerivBound CM := rfl
    · rw [norm_iteratedFDeriv_exp]
      apply Real.exp_le_exp.2
      have := (h.isSmoothWithDerivBound_log_tubeLogWeight _ (h.apply_mem_ball_two hy)).2 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    · have := h.norm_iteratedFDeriv_comp_correction_le F h.isSmoothWithDerivBound_log_tubeLogWeight hy i h1 (by omega)
      calc _ ≤ innerDerivBound CM := this
        _ ≤ innerDerivBound CM + 1 := by linarith
        _ = (innerDerivBound CM + 1) ^ 1 := (pow_one _).symm
        _ ≤ (innerDerivBound CM + 1) ^ i := pow_le_pow_right₀ (by linarith) h1
  have hK2 : 0 ≤ compositionDerivBound CM := by unfold compositionDerivBound; positivity
  have hf1B : ∀ y ∈ ball (0 : RealFourSpace) 1, ∀ n, 1 ≤ n → n ≤ 12 → ‖iteratedFDeriv ℝ n f1 y‖ ≤ a * compositionDerivBound CM := by
    intro y hy n h1 hn
    have hsm : ContDiffAt ℝ ∞ (fun y => (a / errorZoneDepth L) * e y) y := contDiffAt_const.mul (he y hy)
    rw [show f1 = fun y => (a / errorZoneDepth L) * e y - (c.lengthOffset / errorZoneDepth L + 2) from rfl, iteratedFDeriv_sub_const_real_of_ne_zero hsm _ (by omega)]
    have e1 : (fun y => (a / errorZoneDepth L) * e y) = (a / errorZoneDepth L) • e := rfl
    rw [e1, iteratedFDeriv_const_smul_apply ((he y hy).of_le (by exact_mod_cast le_top)), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 := heB y hy n hn
    have h3 : a / errorZoneDepth L ≤ a := div_le_self (by linarith) hL
    exact mul_le_mul h3 h2 (norm_nonneg _) (by linarith)
  intro x hx
  have hev' : (fun y => c.modelBlendWeight L D (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y)) =ᶠ[𝓝 x] smoothStep ∘ f1 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hev y hy
  refine ⟨isSmoothNear_of_eventuallyEq hev' ?_, fun j hj => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact contDiff_smoothStep.contDiffAt.comp y (hf1 y hy)
  · rw [(hev'.iteratedFDeriv ℝ j).self_of_nhds]
    have hf1o : ContDiffOn ℝ ∞ f1 (ball 0 1) := fun z hz => (hf1 z hz).contDiffWithinAt
    have := norm_iteratedFDeriv_comp_le_factorial_mul isOpen_ball isOpen_univ contDiff_smoothStep.contDiffOn hf1o (mapsTo_univ _ _) hx (n := j)
      (C := smoothStepDerivBound) (D := a * compositionDerivBound CM + 1) (fun i hi => norm_iteratedFDeriv_smoothStep_le.2 i (by omega) _) (fun i h1 hi => ?_)
    · calc _ ≤ j ! * smoothStepDerivBound * (a * compositionDerivBound CM + 1) ^ j := this
        _ ≤ 12 ! * smoothStepDerivBound * (a * compositionDerivBound CM + 1) ^ 12 := by
          have h1 : (j ! : ℝ) ≤ 12 ! := by exact_mod_cast Nat.factorial_le hj
          have h2 : (a * compositionDerivBound CM + 1) ^ j ≤ (a * compositionDerivBound CM + 1) ^ 12 :=
            pow_le_pow_right₀ (by nlinarith) hj
          have h3 := norm_iteratedFDeriv_smoothStep_le.1
          gcongr
    · calc _ ≤ a * compositionDerivBound CM := hf1B x hx i h1 (by omega)
        _ ≤ a * compositionDerivBound CM + 1 := by linarith
        _ = (a * compositionDerivBound CM + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by nlinarith) h1

lemma modelBlendWeight_eq_zero_or_errorZoneDepth_le (h : ScaledTubeChartData c L D p α β G PhE εG CM) :
    (∀ y ∈ ball (0 : RealFourSpace) 1, c.modelBlendWeight L D (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) = 0) ∨
      errorZoneDepth L ≤ c.lengthOffset + tubeLogWeight c.initialDepth D p := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨y, hy, hby⟩, hlt⟩ := hc
  rw [h.modelBlendWeight_eq_smoothStep hy] at hby
  have hpos : 0 < tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) / errorZoneDepth L - 2 := by
    by_contra hn; push Not at hn; exact hby (Real.smoothTransition.zero_of_nonpos hn)
  have hb1 : 0 < errorZoneDepth L := by linarith [h.one_le_lengthOffset, h.terminalDepth_nonneg, h.one_le_lengthOffset_add_tubeLogWeight]
  have h2 : 2 * errorZoneDepth L < tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) := by
    have := (lt_div_iff₀ hb1).1 (by linarith : (2 : ℝ) < tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) / errorZoneDepth L)
    linarith
  set F : RealFourSpace → ℝ := fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair x)))
  have hdiff : ∀ x ∈ ball (0 : RealFourSpace) 2, DifferentiableAt ℝ F x := by
    intro x hx
    have := (h.isSmoothWithDerivBound_log_tubeLogWeight x hx).1.self_of_nhds
    have h2 : ContDiffAt ℝ ∞ (fun x => (F x - Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D p)) + Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D p)) x :=
      this.add contDiffAt_const
    simp only [sub_add_cancel] at h2
    exact h2.differentiableAt (by simp)
  have hmv := (convex_ball (0 : RealFourSpace) 2).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun x hx => (h.complexSecondDeriv_coercive_and_mem_deepLocus x hx).2.2.2.2.1) (mem_ball_self (by norm_num)) (h.apply_mem_ball_two hy)
  have hGy := h.correction_mem_ball y hy
  simp only [mem_ball, dist_zero_right] at hGy
  rw [sub_zero] at hmv
  have hF : F (G y) - F 0 ≤ Real.log 2 := by
    have h3 := Real.log_two_gt_d9
    calc F (G y) - F 0 ≤ ‖F (G y) - F 0‖ := Real.le_norm_self _
      _ ≤ 1 / (2 * 10 ^ 5) * ‖G y‖ := hmv
      _ ≤ 1 / (2 * 10 ^ 5) * 2 := by gcongr; linarith
      _ ≤ Real.log 2 := by linarith
  have hF0 : F 0 = Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D p) := by simp only [F, realFourSpaceToComplexPair_zero, scaledExpChart_zero]
  rw [hF0] at hF
  have hq : 0 < c.lengthOffset + tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) := by
    have := (h.complexSecondDeriv_coercive_and_mem_deepLocus _ (h.apply_mem_ball_two hy)).2.2.2.1; linarith [h.one_le_lengthOffset, h.terminalDepth_nonneg]
  have ha := h.one_le_lengthOffset_add_tubeLogWeight
  have h4 : Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))) ≤ Real.log (2 * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) := by
    rw [Real.log_mul (by norm_num) (by linarith)]; simp only [F] at hF; linarith
  have h5 := (Real.log_le_log_iff hq (by linarith)).1 h4
  linarith [h.one_le_lengthOffset]

end ScaledTubeChartData

end MonopoleEquations.TubeChartEstimates
