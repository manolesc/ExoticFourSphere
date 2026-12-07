import MonopoleEquations.QuotientGluingModel.MeridianConstructionConditions
open scoped ComplexConjugate Real Topology
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.MeridianConstruction
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {θ₀ r : ℝ}

lemma coverPointNormalizedCoord_mem_domain_and_logRadius_nonneg [Fact TubeCoordMembership] (hy : MeridianConstructionConditions g C θ₀ r) {z : ℂ} (hz : ‖z‖ ≤ r) (him : 0 ≤ z.im) :
    coverPointNormalizedCoord C θ₀ z ∈ g.normalizedTubeDomain .horizontalNeg ∧ g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ z) ∈ g.setOfLogRadiusGe 0 := by
  have hs := coverPointNormalizedCoord_mem_tubeStrip hy hz
  have hn := abs_re_le_of_norm_le hz
  have hw := abs_le.1 (abs_scaledLogNorm_horizontalNegBaseCoord_le hy hn)
  have hx := scaledLogNorm_localCoordAtOne_horizontalNegBaseCoord_nonneg hy hn
  have hH0 : 0 ≤ C.heightFunction z.im / g.heightUnit :=
    div_nonneg (heightFunction_nonneg C him (by linarith [le_abs_self z.im, abs_im_le_of_norm_le hz, hy.radius_lt_one])) (heightUnit_pos hy).le
  have hH := abs_lt.1 (abs_heightFunction_div_heightUnit_lt_one hy hz)
  have im := ((Fact.out : TubeCoordMembership) g hy.isAdmissible .horizontalNeg (coverPointNormalizedCoord C θ₀ z) hs.1 hs.2.1 hs.2.2.1).1
  refine (im (by rw [scaledLogNorm_coverPointNormalizedCoord_fst]; linarith)).2 ⟨by rw [scaledLogNorm_coverPointNormalizedCoord_fst]; exact hH0, fun j => ?_⟩
  rw [scaledLogNorm_coverPointNormalizedCoord_fst]
  fin_cases j <;> simp [neighborLogRadius, GluingData.neighborOffset, coverPointNormalizedCoord] <;> linarith

lemma coverPointNormalizedCoord_mem_middlePieceAwayFromCorners [Fact TubeCoordMembership] (hy : MeridianConstructionConditions g C θ₀ r) {z : ℂ} (hz : ‖z‖ ≤ r) (him : z.im = 0) :
    coverPointNormalizedCoord C θ₀ z ∈ g.normalizedTubeDomain .horizontalNeg ∧ g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ z) ∈ g.middlePieceAwayFromCorners := by
  have hs := coverPointNormalizedCoord_mem_tubeStrip hy hz
  have hn := abs_re_le_of_norm_le hz
  have hw := abs_le.1 (abs_scaledLogNorm_horizontalNegBaseCoord_le hy hn)
  have hx := scaledLogNorm_localCoordAtOne_horizontalNegBaseCoord_nonneg hy hn
  have h1 : ‖(coverPointNormalizedCoord C θ₀ z).1‖ = 1 := by simp [coverPointNormalizedCoord, him, heightFunction_zero]
  have im := ((Fact.out : TubeCoordMembership) g hy.isAdmissible .horizontalNeg (coverPointNormalizedCoord C θ₀ z) hs.1 hs.2.1 hs.2.2.1).2.1 h1
  refine im.2 fun j => ?_
  fin_cases j <;> simp [cutLevel, GluingData.neighborOffset, coverPointNormalizedCoord] <;> linarith

lemma norm_coverPointNormalizedCoord_fst_of_im_eq_zero {z : ℂ} (him : z.im = 0) : ‖(coverPointNormalizedCoord C θ₀ z).1‖ = 1 := by simp [coverPointNormalizedCoord, him, heightFunction_zero]

lemma normalizedTubeChart_coverPointNormalizedCoord_fst (hy : MeridianConstructionConditions g C θ₀ r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    (g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ z)).1 = -(coverPointNormalizedCoord C θ₀ z).2⁻¹ := by
  have nm := ne_zero_and_re_neg_of_norm_add_one_le (norm_horizontalNegBaseCoord_add_one_le hy (abs_re_le_of_norm_le hz))
  exact normalizedTubeChart_horizontalNeg_fst g _ _ (g.twists.radialTwist_eq_zero _ (by linarith [nm.2.2.2.2.1]))
    (cutoffNearOne_eq_zero_of_one_le_norm_sub_one g.params hy.cutoffRadius_pos hy.cutoffRadius_lt nm.2.2.2.2.2)

lemma re_normalizedTubeChart_coverPointNormalizedCoord_pos (hy : MeridianConstructionConditions g C θ₀ r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    0 < (g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ z)).1.re := by
  rw [normalizedTubeChart_coverPointNormalizedCoord_fst hy hz]; exact (ne_zero_and_re_neg_of_norm_add_one_le (norm_horizontalNegBaseCoord_add_one_le hy (abs_re_le_of_norm_le hz))).2.2.2.1

lemma radialTwist_logNorm_coverPointNormalizedCoord_snd (hy : MeridianConstructionConditions g C θ₀ r) {z : ℂ} (hz : ‖z‖ ≤ r) : g.twists.radialTwist (logNorm (coverPointNormalizedCoord C θ₀ z).2) = 0 :=
  g.twists.radialTwist_eq_zero _ (le_trans (ne_zero_and_re_neg_of_norm_add_one_le (norm_horizontalNegBaseCoord_add_one_le hy (abs_re_le_of_norm_le hz))).2.2.2.2.1 (by norm_num))

lemma norm_meridianTubeCoord (hr : 0 < r) (s : ℝ) : ‖meridianTubeCoord r s‖ = r := by
  unfold meridianTubeCoord
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma im_meridianTubeCoord (s : ℝ) : (meridianTubeCoord r s).im = r * Real.sin (π * s) := by
  unfold meridianTubeCoord; rw [Complex.neg_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring

lemma meridianTubeCoord_zero : meridianTubeCoord r 0 = -(r : ℂ) := by simp [meridianTubeCoord]

lemma meridianTubeCoord_one : meridianTubeCoord r 1 = (r : ℂ) := by
  unfold meridianTubeCoord
  rw [show (((-(π * 1)) : ℝ) : ℂ) * I = -(π * I) by push_cast; ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  ring

lemma neg_meridianTubeCoord_eq_mul_circleExp (s : ℝ) : -meridianTubeCoord r s = (r : ℂ) * (Circle.exp (0 - π * s) : ℂ) := by
  rw [Circle.coe_exp, meridianTubeCoord, neg_neg]; push_cast; ring_nf

lemma continuous_meridianTubeCoord : Continuous (meridianTubeCoord r) := by unfold meridianTubeCoord; fun_prop

lemma continuousAt_localCoordAtOne {E : ℂ} (hE : E + 1 ≠ 0) : ContinuousAt localCoordAtOne E := by
  unfold localCoordAtOne; exact ContinuousAt.div (by fun_prop) (by fun_prop) hE

lemma continuousAt_horizontalNegBaseCoord (hy : MeridianConstructionConditions g C θ₀ r) {ζ : ℂ} (hζ : ‖ζ‖ ≤ g.expNegDepth ^ 2 / 100) : ContinuousAt g.horizontalNegBaseCoord ζ := by
  have e : g.horizontalNegBaseCoord = bubbleMap (g.expNegDepth ^ 2) := funext (horizontalNegBaseCoord_eq_bubbleMap g)
  rw [e]; unfold bubbleMap
  have hd := two_mul_conj_add_ne_zero (a := g.expNegDepth ^ 2) (by have := hy.expNegDepth_pos; positivity) hζ
  exact ContinuousAt.div (by fun_prop) (by fun_prop) hd

lemma exp_add_one_ne_zero_of_norm_lt (D : ℂ) (hD : ‖D‖ < 1 / 2) : exp D + 1 ≠ 0 := by
  intro h
  have e : exp D - 1 = -2 := by linear_combination h
  have := Complex.norm_exp_sub_one_le (x := D) (by linarith)
  rw [e] at this; norm_num at this; linarith

lemma continuousAt_coverPointNormalizedCoord_meridianTubeCoord (hy : MeridianConstructionConditions g C θ₀ r) (s : ℝ) : ContinuousAt (fun s : ℝ => coverPointNormalizedCoord C θ₀ (meridianTubeCoord r s)) s := by
  have hz : ‖meridianTubeCoord r s‖ ≤ r := (norm_meridianTubeCoord hy.radius_pos s).le
  have hn := abs_re_le_of_norm_le hz
  have hi := abs_im_le_of_norm_le hz
  have r1 := hy.radius_lt_one
  have c1 : ContinuousAt (fun s : ℝ => ((Real.exp (C.heightFunction (meridianTubeCoord r s).im) : ℝ) : ℂ)) s := by
    have hH : ContinuousAt C.heightFunction (meridianTubeCoord r s).im :=
      C.contDiffOn_height.continuousOn.continuousAt
        (Ioo_mem_nhds (by linarith [neg_abs_le (meridianTubeCoord r s).im]) (by linarith [le_abs_self (meridianTubeCoord r s).im]))
    have h2 : ContinuousAt (fun s : ℝ => C.heightFunction (meridianTubeCoord r s).im) s :=
      hH.comp (f := fun s : ℝ => (meridianTubeCoord r s).im) (Complex.continuous_im.comp continuous_meridianTubeCoord).continuousAt
    exact (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.comp
      (f := fun s : ℝ => C.heightFunction (meridianTubeCoord r s).im) h2
  have c2 : ContinuousAt (fun s : ℝ => C.collarMap (θ₀, (meridianTubeCoord r s).re)) s :=
    (continuousAt_collarMap_normalCoord C θ₀ _ (by linarith)).comp (f := fun s : ℝ => (meridianTubeCoord r s).re)
      (Complex.continuous_re.comp continuous_meridianTubeCoord).continuousAt
  have c3 : ContinuousAt (fun s : ℝ => exp (C.collarMap (θ₀, (meridianTubeCoord r s).re))) s :=
    Complex.continuous_exp.continuousAt.comp (f := fun s : ℝ => C.collarMap (θ₀, (meridianTubeCoord r s).re)) c2
  have c4 : ContinuousAt (fun s : ℝ => localCoordAtOne (exp (C.collarMap (θ₀, (meridianTubeCoord r s).re)))) s :=
    (continuousAt_localCoordAtOne (exp_add_one_ne_zero_of_norm_lt _ (hy.norm_collarMap_lt_of_abs_le _ hn).1)).comp
      (f := fun s : ℝ => exp (C.collarMap (θ₀, (meridianTubeCoord r s).re))) c3
  have c5 : ContinuousAt (fun s : ℝ => g.horizontalNegBaseCoord (localCoordAtOne (exp (C.collarMap (θ₀, (meridianTubeCoord r s).re))))) s :=
    (continuousAt_horizontalNegBaseCoord hy (hy.norm_collarMap_lt_of_abs_le _ hn).2).comp
      (f := fun s : ℝ => localCoordAtOne (exp (C.collarMap (θ₀, (meridianTubeCoord r s).re)))) c4
  exact c1.prodMk c5

end MonopoleEquations.MeridianConstruction
