import MonopoleEquations.ControlledCharts.ScaledTubeChartPotentialComparison
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma isSmoothNear_of_eventuallyEq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (hfg : f =ᶠ[𝓝 x] g) (hg : IsSmoothNear g x) : IsSmoothNear f x := by
  filter_upwards [hfg.eventuallyEq_nhds, hg] with y h1 h2 using h2.congr_of_eventuallyEq h1

lemma iteratedFDeriv_sub_const_real_of_ne_zero {f : RealFourSpace → ℝ} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x) (a : ℝ) {j : ℕ} (hj : j ≠ 0) :
    iteratedFDeriv ℝ j (fun y => f y - a) x = iteratedFDeriv ℝ j f x := by
  have hf' : ContDiffAt ℝ j f x := hf.of_le (by exact_mod_cast le_top)
  have e : (fun y => f y - a) = f - (fun _ => a) := rfl
  rw [e, iteratedFDeriv_sub_apply hf' contDiffAt_const, iteratedFDeriv_const_of_ne hj]; simp

lemma factorial_mul_two_pow_le_of_le_twelve (j : ℕ) (hj : j ≤ 12) : (j ! : ℝ) * 2 ^ j ≤ 12 ! * 2 ^ 12 := by
  have h1 : (j ! : ℝ) ≤ 12 ! := by exact_mod_cast Nat.factorial_le hj
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ 12 := pow_le_pow_right₀ (by norm_num) hj
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

namespace ScaledTubeChartData
variable [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties]
variable {c : ConstantChoice} {L : ℝ} {D : TubeFace} {p : ComplexTwoSpace} {α β : ℝ} {G PhE : RealFourSpace → RealFourSpace} {εG CM : ℝ}

lemma norm_iteratedFDeriv_comp_correction_le (h : ScaledTubeChartData c L D p α β G PhE εG CM) (F : RealFourSpace → ℝ) (hF : IsSmoothWithDerivBound 13 (ball 0 2) F CM)
    {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 1) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 12) :
    ‖iteratedFDeriv ℝ j (F ∘ G) x‖ ≤ 12 ! * 2 ^ 12 * CM := by
  have hFo : ContDiffOn ℝ ∞ F (ball 0 2) := contDiffOn_of_isSmoothNear (fun y hy => (hF y hy).1)
  have hGo : ContDiffOn ℝ ∞ G (ball 0 1) := fun y hy => (h.contDiffAt_correction hy).contDiffWithinAt
  have hmaps : MapsTo G (ball (0 : RealFourSpace) 1) (ball 0 2) := fun y hy => h.apply_mem_ball_two hy
  have := norm_iteratedFDeriv_comp_le_factorial_mul isOpen_ball isOpen_ball hFo hGo hmaps hx (n := j) (C := CM) (D := 2)
    (fun i hi => (hF _ (h.apply_mem_ball_two hx)).2 i (by omega)) (fun i h1 hi => h.norm_iteratedFDeriv_correction_le hx i h1 (by omega))
  calc _ ≤ j ! * CM * 2 ^ j := this
    _ = (j ! * 2 ^ j) * CM := by ring
    _ ≤ (12 ! * 2 ^ 12) * CM := mul_le_mul_of_nonneg_right (factorial_mul_two_pow_le_of_le_twelve j hj) (by linarith [h.one_le_bound])

lemma isSmoothNear_comp_correction (h : ScaledTubeChartData c L D p α β G PhE εG CM) (F : RealFourSpace → ℝ) (hF : ∀ y ∈ ball (0 : RealFourSpace) 2, IsSmoothNear F y)
    {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 1) : IsSmoothNear (F ∘ G) x := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact (hF _ (h.apply_mem_ball_two hy)).self_of_nhds.comp y (h.contDiffAt_correction hy)

lemma norm_fderiv_comp_correction_le (h : ScaledTubeChartData c L D p α β G PhE εG CM) (F : RealFourSpace → ℝ) (hF : ∀ y ∈ ball (0 : RealFourSpace) 2, IsSmoothNear F y)
    {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 1) (hb : ‖fderiv ℝ F (G x)‖ ≤ 1 / (2 * 10 ^ 5)) :
    ‖fderiv ℝ (F ∘ G) x‖ ≤ 1 / 10 ^ 5 := by
  rw [fderiv_comp x ((hF _ (h.apply_mem_ball_two hx)).self_of_nhds.differentiableAt (by simp))
    ((h.contDiffAt_correction hx).differentiableAt (by simp))]
  calc _ ≤ ‖fderiv ℝ F (G x)‖ * ‖fderiv ℝ G x‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 / (2 * 10 ^ 5) * 2 := mul_le_mul hb (h.norm_fderiv_correction_le_two hx) (norm_nonneg _) (by norm_num)
    _ = 1 / 10 ^ 5 := by norm_num

lemma mem_deepLocus (h : ScaledTubeChartData c L D p α β G PhE εG CM) : p ∈ c.deepLocus D := by
  have := (h.complexSecondDeriv_coercive_and_mem_deepLocus 0 (mem_ball_self (by norm_num))).2.1
  rwa [realFourSpaceToComplexPair_zero, scaledExpChart_zero] at this

lemma logDepth_comp_chart_bounds (h : ScaledTubeChartData c L D p α β G PhE εG CM) (E : TubeFace) {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 1) :
    IsSmoothNear (logDepth c E ∘ realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β)) x ∧
      ‖fderiv ℝ (logDepth c E ∘ realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β)) x‖ ≤ 1 / 10 ^ 5 ∧
      ∀ j ≤ 12, ‖iteratedFDeriv ℝ j (fun y => logDepth c E (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) -
        logDepth c E (complexPairToRealFourSpace (tubeChart c.parameters D p))) x‖ ≤ 12 ! * 2 ^ 12 * CM + 2 * CM := by
  have hCM := h.one_le_bound
  have hK : (0 : ℝ) ≤ 12 ! * 2 ^ 12 * CM := by positivity
  obtain ⟨hpD, hpN, hpO⟩ := h.depth_tubeChart p h.mem_deepLocus
  have hLy : ∀ y ∈ ball (0 : RealFourSpace) 1, logDepth c E (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) =
      Real.log (c.lengthOffset + c.depth E (tubeChart c.parameters D (scaledExpChart p α β (realFourSpaceToComplexPair (G y))))) := by
    intro y hy; unfold logDepth; rw [h.realFourSpaceToComplexPair_chart_eq_tubeChart hy]
  have hLu : logDepth c E (complexPairToRealFourSpace (tubeChart c.parameters D p)) = Real.log (c.lengthOffset + c.depth E (tubeChart c.parameters D p)) := by
    unfold logDepth; rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]
  by_cases hED : E = D
  · subst hED
    set F : RealFourSpace → ℝ := fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth E (scaledExpChart p α β (realFourSpaceToComplexPair x))) - Real.log (c.lengthOffset + tubeLogWeight c.initialDepth E p)
    have hev : (fun y => logDepth c E (realMapOfComplexPairMap (faceChart E ∘ scaledExpChart (tubeCoordChange c.parameters E p) α β) y) - logDepth c E (complexPairToRealFourSpace (tubeChart c.parameters E p)))
        =ᶠ[𝓝 x] F ∘ G := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [hLy y hy, hLu, (h.depth_tubeChart _ (h.scaledExpChart_mem_deepLocus hy)).1, hpD]; rfl
    have hev2 : logDepth c E ∘ realMapOfComplexPairMap (faceChart E ∘ scaledExpChart (tubeCoordChange c.parameters E p) α β) =ᶠ[𝓝 x]
        fun y => (F ∘ G) y + Real.log (c.lengthOffset + tubeLogWeight c.initialDepth E p) := by
      filter_upwards [hev] with y hy
      have := congrArg (fun t => t + logDepth c E (complexPairToRealFourSpace (tubeChart c.parameters E p))) hy
      simp only [sub_add_cancel] at this
      rw [Function.comp_apply, this, hLu, hpD]
    have hsm : IsSmoothNear (F ∘ G) x := h.isSmoothNear_comp_correction F (fun y hy => (h.isSmoothWithDerivBound_log_tubeLogWeight y hy).1) hx
    refine ⟨isSmoothNear_of_eventuallyEq hev2 ?_, ?_, fun j hj => ?_⟩
    · filter_upwards [hsm] with y hy using hy.add contDiffAt_const
    · rw [hev2.fderiv_eq, fderiv_add_const]
      apply h.norm_fderiv_comp_correction_le F (fun y hy => (h.isSmoothWithDerivBound_log_tubeLogWeight y hy).1) hx
      have := (h.complexSecondDeriv_coercive_and_mem_deepLocus _ (h.apply_mem_ball_two hx)).2.2.2.2.1
      simp only [F]
      rwa [fderiv_sub_const]
    · rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [norm_iteratedFDeriv_zero]
        have := (h.isSmoothWithDerivBound_log_tubeLogWeight _ (h.apply_mem_ball_two hx)).2 0 (by norm_num)
        rw [norm_iteratedFDeriv_zero] at this
        simp only [Function.comp_apply]; linarith
      · have := h.norm_iteratedFDeriv_comp_correction_le F (h.isSmoothWithDerivBound_log_tubeLogWeight) hx j hj1 hj; linarith
  · by_cases hEN : ∃ j0, E = neighborFace D j0
    · obtain ⟨j0, rfl⟩ := hEN
      set F : RealFourSpace → ℝ := fun x => Real.log (c.lengthOffset + c.neighbourDepth D j0 (scaledExpChart p α β (realFourSpaceToComplexPair x)).2)
      have hF0 : F 0 = Real.log (c.lengthOffset + c.neighbourDepth D j0 p.2) := by simp only [F]; rw [realFourSpaceToComplexPair_zero, scaledExpChart_zero]
      have hev : (fun y => logDepth c (neighborFace D j0) (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) -
          logDepth c (neighborFace D j0) (complexPairToRealFourSpace (tubeChart c.parameters D p))) =ᶠ[𝓝 x] fun y => (F ∘ G) y - F 0 := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        rw [hLy y hy, hLu, (h.depth_tubeChart _ (h.scaledExpChart_mem_deepLocus hy)).2.1 j0, hpN j0, hF0]; rfl
      have hev2 : logDepth c (neighborFace D j0) ∘ realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) =ᶠ[𝓝 x] F ∘ G := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        rw [Function.comp_apply, hLy y hy, (h.depth_tubeChart _ (h.scaledExpChart_mem_deepLocus hy)).2.1 j0]; rfl
      have hsm : IsSmoothNear (F ∘ G) x := h.isSmoothNear_comp_correction F (fun y hy => (h.isSmoothWithDerivBound_log_neighbourDepth j0 y hy).1) hx
      refine ⟨isSmoothNear_of_eventuallyEq hev2 hsm, ?_, fun j hj => ?_⟩
      · rw [hev2.fderiv_eq]
        exact h.norm_fderiv_comp_correction_le F (fun y hy => (h.isSmoothWithDerivBound_log_neighbourDepth j0 y hy).1) hx ((h.complexSecondDeriv_coercive_and_mem_deepLocus _ (h.apply_mem_ball_two hx)).2.2.2.2.2 j0)
      · rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · rw [norm_iteratedFDeriv_zero]
          have h1 := (h.isSmoothWithDerivBound_log_neighbourDepth j0 _ (h.apply_mem_ball_two hx)).2 0 (by norm_num)
          have h2 := (h.isSmoothWithDerivBound_log_neighbourDepth j0 0 (mem_ball_self (by norm_num))).2 0 (by norm_num)
          rw [norm_iteratedFDeriv_zero] at h1 h2
          simp only [Function.comp_apply]
          calc _ ≤ ‖F (G x)‖ + ‖F 0‖ := norm_sub_le _ _
            _ ≤ CM + CM := add_le_add h1 h2
            _ ≤ _ := by linarith
        · rw [iteratedFDeriv_sub_const_real_of_ne_zero (hsm.self_of_nhds) _ (by omega)]
          have := h.norm_iteratedFDeriv_comp_correction_le F (h.isSmoothWithDerivBound_log_neighbourDepth j0) hx j hj1 hj; linarith
    · push Not at hEN
      have hev : (fun y => logDepth c E (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) -
          logDepth c E (complexPairToRealFourSpace (tubeChart c.parameters D p))) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        rw [hLy y hy, hLu, (h.depth_tubeChart _ (h.scaledExpChart_mem_deepLocus hy)).2.2 E hED hEN, hpO E hED hEN, sub_self]
      have hev2 : logDepth c E ∘ realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) =ᶠ[𝓝 x] fun _ => Real.log c.lengthOffset := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        rw [Function.comp_apply, hLy y hy, (h.depth_tubeChart _ (h.scaledExpChart_mem_deepLocus hy)).2.2 E hED hEN, add_zero]
      refine ⟨isSmoothNear_of_eventuallyEq hev2 (Eventually.of_forall fun _ => contDiffAt_const), ?_, fun j hj => ?_⟩
      · rw [hev2.fderiv_eq]; simp
      · rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · rw [norm_iteratedFDeriv_zero]; simp; positivity
        · rw [iteratedFDeriv_const_of_ne (by omega)]; simp; positivity

end ScaledTubeChartData

end MonopoleEquations.TubeChartEstimates
