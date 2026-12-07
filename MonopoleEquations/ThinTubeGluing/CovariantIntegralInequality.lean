import MonopoleEquations.ThinTubeGluing.SegmentIndicatorVolumeBound
open scoped Topology RealInnerProductSpace ContDiff ENNReal NNReal
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.CovariantJetNormEstimates

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem exists_integral_norm_sq_le_integral_covariantDeriv_add (K K' U O : Set RealFourSpace) (hK : IsCompact K) (hK' : IsCompact K') (hU : IsOpen U)
    (hKK' : K ⊆ K') (hK'U : K' ⊆ U) (hconv : Convex ℝ K') (e : Frame) (he : e.IsSmoothOn U)
    (Γ : Connection W) (hΓs : ContDiffOn ℝ ∞ Γ U) (hΓ : ∀ x ∈ U, ∀ i v, ⟪Γ x i v, v⟫ = 0)
    (b : RealFourSpace → W →L[ℝ] W') (hb : ContDiffOn ℝ ∞ b U) (hO : IsOpen O) (hne : O.Nonempty)
    (hOsub : O ⊆ K') (hinj : ∀ x ∈ O, Function.Injective (b x)) :
    ∃ P, 0 ≤ P ∧ ∀ ξ : RealFourSpace → W, ContDiffOn ℝ ∞ ξ U →
      ∫ x in K, ‖ξ x‖ ^ 2 ≤ P * ((∫ x in K', ‖covariantDeriv e Γ ξ x‖ ^ 2) + ∫ x in K', ‖b x (ξ x)‖ ^ 2) := by
  classical
  obtain ⟨z, r, c, hr, hc, hBO, hBc⟩ :=
    exists_ball_norm_sq_le_mul_norm_sq_of_injective U O hU hO (hOsub.trans hK'U) hne b hb.continuousOn hinj
  obtain ⟨L, hL, hseg⟩ := exists_norm_sq_le_add_segment_integral_covariantDeriv K' U hK' hU hK'U hconv e he Γ hΓs hΓ
  set B := ball z r with hBdef
  have hBK' : B ⊆ K' := hBO.trans hOsub
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  set vB := (volume B).toReal
  set vK := (volume K).toReal
  have hvB : volume B = ENNReal.ofReal vB := (ENNReal.ofReal_toReal hBt).symm
  have hvK : volume K = ENNReal.ofReal vK := (ENNReal.ofReal_toReal hK.measure_lt_top.ne).symm
  have hvBpos : 0 < vB := ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' hBt
  have hvK0 : 0 ≤ vK := ENNReal.toReal_nonneg
  refine ⟨Real.exp L / vB * (c * vK + L * (8 * (vK + vB))), by positivity, fun ξ hξ => ?_⟩
  set g : RealFourSpace → ℝ := fun w => ‖covariantDeriv e Γ ξ w‖ ^ 2 with hg
  set a : RealFourSpace → ℝ := fun w => ‖b w (ξ w)‖ ^ 2 with ha
  set s : RealFourSpace → ℝ := fun w => ‖ξ w‖ ^ 2 with hs
  have hgc : ContinuousOn g U := (contDiffOn_covariantDeriv he hΓs hξ).continuousOn.norm.pow 2
  have hac : ContinuousOn a U := (hb.continuousOn.clm_apply hξ.continuousOn).norm.pow 2
  have hsc : ContinuousOn s U := hξ.continuousOn.norm.pow 2
  set H : RealFourSpace → ℝ≥0∞ := K'.indicator (fun w => ENNReal.ofReal (g w)) with hH
  have hHm : Measurable H := by
    rw [hH, ← Set.piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise
      (ENNReal.continuous_ofReal.comp_continuousOn (hgc.mono hK'U)) continuousOn_const hK'.measurableSet
  have hpt := ofReal_le_add_segment_lintegral_indicator K K' hKK' hconv B hBK' g s a (hgc.mono hK'U) (fun w => by positivity) L c hL
    (fun x hx y hy => hseg ξ hξ x hx y hy) (fun y hy => hBc y hy (ξ y)) (fun w => by positivity)
  have hA : AEMeasurable (fun y => ENNReal.ofReal (c * a y)) (volume.restrict B) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.mul hac).mono (hBK'.trans hK'U))).aemeasurable measurableSet_ball
  have hmain := volume_mul_setLIntegral_le_of_segment_bound K B hK.measurableSet measurableSet_ball hBt H hHm
    (fun x => ENNReal.ofReal (Real.exp (-L) * s x)) (fun y => ENNReal.ofReal (c * a y)) hA
    (ENNReal.ofReal L) ENNReal.ofReal_ne_top hpt
  have iK : IntegrableOn (fun x => Real.exp (-L) * s x) K :=
    ((continuousOn_const.mul hsc).mono (hKK'.trans hK'U)).integrableOn_compact hK
  have ia : IntegrableOn (fun x => c * a x) K' :=
    ((continuousOn_const.mul hac).mono hK'U).integrableOn_compact hK'
  have ig : IntegrableOn g K' := (hgc.mono hK'U).integrableOn_compact hK'
  have e1 : ∫⁻ x in K, ENNReal.ofReal (Real.exp (-L) * s x) =
      ENNReal.ofReal (∫ x in K, Real.exp (-L) * s x) :=
    (ofReal_integral_eq_lintegral_ofReal iK (Filter.Eventually.of_forall fun x => by positivity)).symm
  have e2 : ∫⁻ y in B, ENNReal.ofReal (c * a y) ≤ ENNReal.ofReal (∫ x in K', c * a x) := by
    rw [ofReal_integral_eq_lintegral_ofReal ia (Filter.Eventually.of_forall fun x => by positivity)]
    exact lintegral_mono_set hBK'
  have e3 : ∫⁻ w, H w = ENNReal.ofReal (∫ x in K', g x) := by
    rw [hH, lintegral_indicator hK'.measurableSet,
      ofReal_integral_eq_lintegral_ofReal ig (Filter.Eventually.of_forall fun x => by positivity)]
  rw [e1, e3, hvB, hvK] at hmain
  have hmain' : ENNReal.ofReal (vB * ∫ x in K, Real.exp (-L) * s x) ≤
      ENNReal.ofReal (vK * (∫ x in K', c * a x) + L * (8 * (vK + vB) * ∫ x in K', g x)) := by
    have hIa : 0 ≤ ∫ x in K', c * a x := setIntegral_nonneg hK'.measurableSet fun x _ => by positivity
    have hIg : 0 ≤ ∫ x in K', g x := setIntegral_nonneg hK'.measurableSet fun x _ => by positivity
    have h8 : (0:ℝ) ≤ 8 * (vK + vB) := by positivity
    rw [ENNReal.ofReal_mul hvBpos.le, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hvK0, ENNReal.ofReal_mul hL, ENNReal.ofReal_mul h8,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8), ENNReal.ofReal_add hvK0 hvBpos.le,
      ENNReal.ofReal_ofNat]
    refine hmain.trans ?_
    gcongr
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by
    have hIa : 0 ≤ ∫ x in K', c * a x := setIntegral_nonneg hK'.measurableSet fun x _ => by positivity
    have hIg : 0 ≤ ∫ x in K', g x := setIntegral_nonneg hK'.measurableSet fun x _ => by positivity
    positivity)).1 hmain'
  simp only [integral_const_mul] at hreal
  have hIa : 0 ≤ ∫ x in K', a x := setIntegral_nonneg hK'.measurableSet fun x _ => by positivity
  have hIg : 0 ≤ ∫ x in K', g x := setIntegral_nonneg hK'.measurableSet fun x _ => by positivity
  set IK := ∫ x in K, s x
  set Ia := ∫ x in K', a x
  set Ig := ∫ x in K', g x
  have h1 : vK * (c * Ia) + L * (8 * (vK + vB) * Ig) ≤ (c * vK + L * (8 * (vK + vB))) * (Ig + Ia) := by
    have t1 : 0 ≤ c * vK * Ig := by positivity
    have t2 : 0 ≤ L * (8 * (vK + vB)) * Ia := by positivity
    nlinarith
  calc IK = Real.exp L * (vB * (Real.exp (-L) * IK)) / vB := by
        rw [Real.exp_neg]; field_simp
    _ ≤ Real.exp L * ((c * vK + L * (8 * (vK + vB))) * (Ig + Ia)) / vB := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hreal.trans h1) (Real.exp_pos L).le) hvBpos.le
    _ = _ := by ring

end MonopoleEquations.CovariantJetNormEstimates
