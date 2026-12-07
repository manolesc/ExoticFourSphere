import MonopoleEquations.QuotientGluingModel.DoubleArctanAngle
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient Metric
noncomputable section
namespace MonopoleEquations.BubbleCollarCurves
open MonopoleEquations.BubbleGluing

section
variable {g : GluingData} (C : FixedCurveCollar g)

theorem horizontalDeckPoint_zero_mem_tubeStrip [Fact TubeCoordMembership] (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) {v : ℝ} (h1 : angleExpNegDepth g ≤ v) (h2 : v ≤ 3) :
    horizontalDeckPoint C v 0 ∈ g.tubeStrip .horizontalDeck 1 ∧ horizontalDeckPoint C v 0 ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C v 0) ∈ g.middlePieceAwayFromCorners := by
  obtain ⟨s1, s2⟩ := collarMapReAlongCurve_bounds_of_le_three C hP h1 h2
  have hL := hP.depth_ge
  have hc : Real.cos v ≤ cosAngleExpNegDepth g := cos_le_cosAngleExpNegDepth g (expNegDepth_lt_one hP) h1 (by
    have := angleExpNegDepth_lt_one hP; have := Real.pi_gt_three; linarith)
  obtain ⟨hne, her⟩ := exp_ne_one_and_neighborOffset_nonneg (g := g) hP (a := collarMapReAlongCurve C v - ((0 : ℤ) : ℝ) * g.depth) (v := v)
    (by push_cast; linarith) (by push_cast; linarith) (Or.inl hc)
  have hp := horizontalDeckPoint_fst_ne_zero_and_snd_ne_zero C v 0
  exact ⟨mem_tubeStrip_horizontalDeck_of_scaledLogNorm_eq C hP hp.1 hp.2 hne (scaledLogNorm_horizontalDeckPoint_fst C v 0) her, tubeChart_horizontalDeck_mem_middlePieceAwayFromCorners C hg hP hp.1 hp.2 hne (scaledLogNorm_horizontalDeckPoint_fst C v 0) her⟩

theorem horizontalDeckPoint_neg_one_mem_tubeStrip [Fact TubeCoordMembership] (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) {v : ℝ} (h1 : 3 ≤ v) (h2 : v ≤ 4 * π - angleExpNegDepth g) :
    horizontalDeckPoint C v (-1) ∈ g.tubeStrip .horizontalDeck 1 ∧ horizontalDeckPoint C v (-1) ∈ g.normalizedTubeDomain .horizontalDeck ∧
      g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C v (-1)) ∈ g.middlePieceAwayFromCorners := by
  obtain ⟨s1, s2⟩ := collarMapReAlongCurve_bounds_of_three_le C hP h1 h2
  have hL := hP.depth_ge
  have hv := angleExpNegDepth_lt_one hP; have hv0 := angleExpNegDepth_pos g; have := Real.pi_gt_three
  have hc : Real.cos v ≤ cosAngleExpNegDepth g ∨ 3 ≤ Real.exp (collarMapReAlongCurve C v - ((-1 : ℤ) : ℝ) * g.depth) := by
    by_cases hv2 : v ≤ 2 * π + 2
    · right
      rw [collarMapReAlongCurve_eq_neg_half_depth C (by linarith) hv2]
      have := Real.add_one_le_exp (-(g.depth / 2) - ((-1 : ℤ) : ℝ) * g.depth)
      push_cast at this ⊢; linarith
    · left
      rw [← Real.cos_sub_two_pi]
      exact cos_le_cosAngleExpNegDepth g (expNegDepth_lt_one hP) (by linarith) (by linarith)
  obtain ⟨hne, her⟩ := exp_ne_one_and_neighborOffset_nonneg (g := g) hP (a := collarMapReAlongCurve C v - ((-1 : ℤ) : ℝ) * g.depth) (v := v)
    (by push_cast; linarith) (by push_cast; linarith) hc
  have hp := horizontalDeckPoint_fst_ne_zero_and_snd_ne_zero C v (-1)
  exact ⟨mem_tubeStrip_horizontalDeck_of_scaledLogNorm_eq C hP hp.1 hp.2 hne (scaledLogNorm_horizontalDeckPoint_fst C v _) her, tubeChart_horizontalDeck_mem_middlePieceAwayFromCorners C hg hP hp.1 hp.2 hne (scaledLogNorm_horizontalDeckPoint_fst C v _) her⟩

theorem bubbleFacePoint_mem_strip_domain_and_tube [Fact TubeCoordMembership] (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) {t : ℝ} (ht : |t| ≤ g.expNegDepth) :
    bubbleFacePoint C t ∈ g.tubeStrip .horizontalNeg 1 ∧ bubbleFacePoint C t ∈ g.normalizedTubeDomain .horizontalNeg ∧ g.normalizedTubeChart .horizontalNeg (bubbleFacePoint C t) ∈ g.middlePieceAwayFromCorners :=
  ⟨bubbleFacePoint_mem_strip C hP ht, tubeChart_bubbleFacePoint_mem_middlePieceAwayFromCorners C hg hP ht⟩

theorem continuous_horizontalDeckPoint (j : ℤ) : Continuous fun v => horizontalDeckPoint C v j := by
  have hb : Continuous g.twists.areaTwist := g.twists.contDiff_areaTwist.continuous
  have hS : Continuous g.areaCoord := g.contDiff_areaCoord.continuous
  have hs := continuous_collarMapReAlongCurve C
  unfold horizontalDeckPoint
  fun_prop

theorem continuous_bubbleFacePoint : Continuous fun t : ℝ => bubbleFacePoint C t := by
  unfold bubbleFacePoint
  refine continuous_const.prodMk ?_
  have e : (fun t : ℝ => g.horizontalNegBaseCoord (t * I)) = fun t => -expNegDepthSqAddImag g t / expNegDepthSqAddImag g (-t) := by
    funext t; rw [horizontalNegBaseCoord_ofReal_mul_I, conj_expNegDepthSqAddImag]
  rw [e]
  refine Continuous.div (by unfold expNegDepthSqAddImag; fun_prop) (by unfold expNegDepthSqAddImag; fun_prop) fun t => expNegDepthSqAddImag_ne_zero g _
end

theorem phase_eq_circleExp_add_arg_of_re_pos {x : ℂ} (u : ℝ) (hK : 0 < (x * exp (-((u : ℂ) * I))).re) :
    phase x = Circle.exp (u + arg (x * exp (-((u : ℂ) * I)))) := by
  set K := x * exp (-((u : ℂ) * I)) with hKd
  have hK0 : K ≠ 0 := fun h => by rw [h, zero_re] at hK; exact lt_irrefl _ hK
  have hx : x = K * exp ((u : ℂ) * I) := by
    rw [hKd, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hK' := norm_mul_exp_arg_mul_I K
  have e : x = ((‖K‖ : ℝ) : ℂ) * exp (((u + arg K : ℝ) : ℂ) * I) := by
    rw [hx]; conv_lhs => rw [← hK']
    rw [mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
  rw [e, phase_ofReal_mul_exp_mul_I (norm_pos_iff.2 hK0)]

theorem conj_div_mul_exp_two_arg_eq_one {a : ℂ} (ha : a ≠ 0) : conj a / a * exp (((2 * arg a : ℝ) : ℂ) * I) = 1 := by
  have h := norm_mul_exp_arg_mul_I a
  have hc : conj a = ((‖a‖ : ℝ) : ℂ) * exp (-((arg a : ℂ) * I)) := by
    conv_lhs => rw [← h]
    rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I]; ring_nf
  have hn : ((‖a‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_pos_iff.2 ha).ne'
  have he : exp ((arg a : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  calc conj a / a * exp (((2 * arg a : ℝ) : ℂ) * I)
      = ((‖a‖ : ℝ) : ℂ) * (exp (-((arg a : ℂ) * I)) * exp (((2 * arg a : ℝ) : ℂ) * I)) / a := by
        rw [hc]; ring
    _ = ((‖a‖ : ℝ) : ℂ) * exp ((arg a : ℂ) * I) / a := by
        rw [← Complex.exp_add]; congr 3; push_cast; ring
    _ = 1 := by rw [h, div_self ha]

end MonopoleEquations.BubbleCollarCurves
