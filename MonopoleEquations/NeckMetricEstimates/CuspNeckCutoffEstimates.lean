import MonopoleEquations.NeckMetricEstimates.CuspWidthProfile
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.CuspRegionPositivity
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem continuous_height : Continuous (BubblingData.height : RealFourSpace → ℝ) := by
  have : (BubblingData.height : RealFourSpace → ℝ) = fun y => -(piLpProj ℝ (0 : Fin 4) y) := rfl
  rw [this]; exact (piLpProj ℝ (0 : Fin 4)).continuous.neg

section
variable (K : BubblingData)

theorem eventually_interpolationWeight_eq_zero (h : K.NumericalHypotheses) (p : ℝ) (x : RealFourSpace)
    (hcM : ContinuousAt (fun q : ℝ × RealFourSpace => K.widthOfDepth q.1 (K.baseDepth q.2)) (p, x)) (hcb : ContinuousAt K.baseDepth x)
    (hRg : K.IsAdmissibleHeightDepth p (BubblingData.height x) (K.baseDepth x)) (hXX : K.shiftedHeight x < 11 / 20 * K.widthAt p x) (hp : 0 < p)
    (h1 : K.kappa * √K.gluing.depth < K.constants.lengthOffset + K.baseDepth x) (h2 : K.constants.lengthOffset + K.baseDepth x < K.kappa * K.gluing.depth)
    (h3 : 2 * K.kappa * K.widthOfDepth p (K.baseDepth x) < BubblingData.height x) : ∀ᶠ q in 𝓝 (p, x), K.interpolationWeight q.1 q.2 = 0 := by
  have hk0 := h.2.1
  have hk1 := h.2.2.1
  have hL := (depth_bounds_of_numericalHypotheses K h).2.1
  have hM := fullWidth_le_widthOfDepth K h p (K.baseDepth x); have hML := two_mul_depth_add_two_le_fullWidth K h
  have hbL := hRg.2.2.1
  have hb2 : ContinuousAt (fun q : ℝ × RealFourSpace => K.baseDepth q.2) (p, x) :=
    ContinuousAt.comp (g := K.baseDepth) (f := Prod.snd) (x := (p, x)) hcb continuousAt_snd
  have ha2 : ContinuousAt (fun q : ℝ × RealFourSpace => BubblingData.height q.2) (p, x) := (continuous_height.comp continuous_snd).continuousAt
  have e1 : ∀ᶠ q in 𝓝 (p, x), (0 : ℝ) < q.1 := continuousAt_const.eventually_lt continuousAt_fst hp
  have e2 : ∀ᶠ q in 𝓝 (p, x), K.kappa * √K.gluing.depth < K.constants.lengthOffset + K.baseDepth q.2 :=
    continuousAt_const.eventually_lt (continuousAt_const.add hb2) h1
  have e3 : ∀ᶠ q in 𝓝 (p, x), K.constants.lengthOffset + K.baseDepth q.2 < K.kappa * K.gluing.depth :=
    (continuousAt_const.add hb2).eventually_lt continuousAt_const h2
  have e4 : ∀ᶠ q in 𝓝 (p, x), 2 * K.kappa * K.widthOfDepth q.1 (K.baseDepth q.2) < BubblingData.height q.2 :=
    (continuousAt_const.mul hcM).eventually_lt ha2 h3
  have e5 : ∀ᶠ q in 𝓝 (p, x), (0 : ℝ) < K.widthOfDepth q.1 (K.baseDepth q.2) :=
    continuousAt_const.eventually_lt hcM (by linarith)
  have e6 : ∀ᶠ q in 𝓝 (p, x), 2 * K.kappa * K.widthOfDepth q.1 (K.baseDepth q.2) <
      K.widthOfDepth q.1 (K.baseDepth q.2) - K.baseDepth q.2 - BubblingData.height q.2 :=
    (continuousAt_const.mul hcM).eventually_lt ((hcM.sub hb2).sub ha2) (by
      unfold BubblingData.shiftedHeight BubblingData.widthAt at hXX
      show 2 * K.kappa * K.widthOfDepth p (K.baseDepth x) < K.widthOfDepth p (K.baseDepth x) - K.baseDepth x - BubblingData.height x
      have := mul_le_mul_of_nonneg_right hk1 (by linarith : (0:ℝ) ≤ K.widthOfDepth p (K.baseDepth x))
      linarith)
  filter_upwards [e1, e2, e3, e4, e5, e6] with q f1 f2 f3 f4 f5 f6
  have hs : 0 < K.kappa * √K.gluing.depth := lt_of_lt_of_le (by norm_num) h.2.2.2.2
  unfold BubblingData.interpolationWeight BubblingData.parameterSwitch BubblingData.neckCutoff BubblingData.depthCutoff BubblingData.oppositeHeight BubblingData.widthAt
  rw [smoothStep_of_one_le (by linarith : (1:ℝ) ≤ q.1 + 1)]
  rw [smoothStep_of_one_le (x := Real.log ((K.constants.lengthOffset + K.baseDepth q.2) / (K.kappa * √K.gluing.depth)) + 1)
    (by have := Real.log_nonneg ((one_le_div hs).mpr f2.le); linarith)]
  rw [smoothStep_of_one_le (x := Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + K.baseDepth q.2)) + 1)
    (by have := Real.log_nonneg ((one_le_div (by linarith)).mpr f3.le); linarith)]
  rw [smoothStep_of_one_le (x := BubblingData.height q.2 / K.widthOfDepth q.1 (K.baseDepth q.2) / K.kappa - 1)
    (by rw [div_div, le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith)]
  rw [smoothStep_of_one_le (x := (K.widthOfDepth q.1 (K.baseDepth q.2) - K.baseDepth q.2 - BubblingData.height q.2) / K.widthOfDepth q.1 (K.baseDepth q.2) / K.kappa - 1)
    (by rw [div_div, le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith)]
  ring

theorem mul_widthAt_lt_height_of_neckCutoff_ne_zero (h : K.NumericalHypotheses) (p : ℝ) (x : RealFourSpace) (hM : 0 < K.widthAt p x) (hk : K.neckCutoff p x ≠ 0) :
    K.kappa * K.widthAt p x < BubblingData.height x := by
  by_contra hc; push Not at hc
  apply hk
  have hk0 := h.2.1
  have : BubblingData.height x / K.widthAt p x / K.kappa - 1 ≤ 0 := by
    rw [div_div, sub_nonpos, div_le_one (by positivity)]; linarith
  unfold BubblingData.neckCutoff; rw [smoothStep_of_nonpos this]; ring

theorem neckCutoff_ne_zero_of_interpolationWeight_ne_one (p : ℝ) (x : RealFourSpace) (hz : K.interpolationWeight p x ≠ 1) : K.neckCutoff p x ≠ 0 := by
  intro hk; apply hz; unfold BubblingData.interpolationWeight; rw [hk]; ring

theorem exists_abs_deriv_widthOfDepth_le (hPB : ProfileJetBounds) (κ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : BubblingData, K.NumericalHypotheses → K.kappa = κ → ∀ p a b, 2 < a →
    K.IsAdmissibleHeightDepth p a b → |deriv (fun b' => K.widthOfDepth p b') b| ≤ C * K.widthOfDepth p b / (K.constants.lengthOffset + b) := by
  obtain ⟨C, hC⟩ := hPB.2 κ 1
  refine ⟨|C|, abs_nonneg C, fun K hN hκ p a b ha hRg => ?_⟩
  have hA := hN.1
  have hb := hRg.2.1
  have hMp := widthOfDepth_pos K hN p b
  obtain ⟨-, hJ, -⟩ := hC K hN hκ p a b ha hb
  set g : ℝ × ℝ → ℝ := fun t => Real.log (K.widthOfDepth p ((K.constants.lengthOffset + b) * t.2 - K.constants.lengthOffset)) - Real.log (K.widthOfDepth p b) with hg
  have hmem : ((1 : ℝ), (1 : ℝ)) ∈ {t : ℝ × ℝ | |t.1 - 1| ≤ 1 / 2 ∧ |t.2 - 1| ≤ 1 / 2 ∧
      K.IsAdmissibleHeightDepth p (a * t.1) ((K.constants.lengthOffset + b) * t.2 - K.constants.lengthOffset)} := by
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, mul_one, add_sub_cancel_left]
    exact ⟨by norm_num, by norm_num, hRg⟩
  obtain ⟨hsm, hbd⟩ := hJ _ hmem
  have hn : ‖fderiv ℝ g (1, 1)‖ ≤ C := by
    have := hbd 1 le_rfl; rwa [norm_iteratedFDeriv_one] at this
  have hdg : DifferentiableAt ℝ g (1, 1) := hsm.self_of_nhds.differentiableAt (by simp)
  have hd1 : HasDerivAt (fun s : ℝ => g (1, s)) (fderiv ℝ g (1, 1) (0, 1)) 1 :=
    hdg.hasFDerivAt.comp_hasDerivAt (x := (1 : ℝ)) (f := fun s : ℝ => ((1 : ℝ), s))
      ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).prodMk (hasDerivAt_id (1 : ℝ)))
  have hsmM := ((hPB.1 K hN p a b hRg).2.1).self_of_nhds
  have hdM : DifferentiableAt ℝ (fun b' => K.widthOfDepth p b') b :=
    (hsmM.differentiableAt (by simp)).comp b (differentiableAt_const p |>.prodMk differentiableAt_id)
  have hl : HasDerivAt (fun s : ℝ => (K.constants.lengthOffset + b) * s - K.constants.lengthOffset) (K.constants.lengthOffset + b) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (K.constants.lengthOffset + b)).sub_const K.constants.lengthOffset
  have hl1 : (K.constants.lengthOffset + b) * 1 - K.constants.lengthOffset = b := by ring
  have hc : HasDerivAt (fun s : ℝ => K.widthOfDepth p ((K.constants.lengthOffset + b) * s - K.constants.lengthOffset))
      (deriv (fun b' => K.widthOfDepth p b') b * (K.constants.lengthOffset + b)) 1 := by
    have this : HasDerivAt (fun b' => K.widthOfDepth p b') (deriv (fun b' => K.widthOfDepth p b') b)
        ((K.constants.lengthOffset + b) * 1 - K.constants.lengthOffset) := by rw [hl1]; exact hdM.hasDerivAt
    exact HasDerivAt.comp (h₂ := fun b' => K.widthOfDepth p b') (h := fun s : ℝ => (K.constants.lengthOffset + b) * s - K.constants.lengthOffset) 1 this hl
  have hd2 : HasDerivAt (fun s : ℝ => g (1, s))
      (deriv (fun b' => K.widthOfDepth p b') b * (K.constants.lengthOffset + b) / K.widthOfDepth p b) 1 := by
    have := (hc.log (by rw [hl1]; exact hMp.ne')).sub_const (Real.log (K.widthOfDepth p b))
    rw [hl1] at this
    exact this
  have e := hd1.unique hd2
  have hb1 : |fderiv ℝ g (1, 1) (0, 1)| ≤ C := by
    have := (fderiv ℝ g (1, 1)).le_opNorm ((0 : ℝ), (1 : ℝ))
    simp only [Prod.norm_mk, norm_zero, norm_one, max_eq_right zero_le_one, mul_one] at this
    rw [← Real.norm_eq_abs]; linarith
  rw [e, abs_div, abs_mul, abs_of_pos hMp, abs_of_pos (by linarith : (0:ℝ) < K.constants.lengthOffset + b)] at hb1
  rw [le_div_iff₀ (by linarith), mul_comm |C| _]
  rw [div_le_iff₀ hMp] at hb1
  have := le_abs_self C
  nlinarith
end
end MonopoleEquations.CuspRegionPositivity
