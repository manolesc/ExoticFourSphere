import MonopoleEquations.QuotientGluingModel.MiddleDomainTubeStripIff
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeStripMembership
open MonopoleEquations.BubbleGluing

lemma depth_pos (g : GluingData) (hP : g.CutoffProfileProperties) : 0 < g.depth := by linarith [hP.depth_ge]

lemma scaledLogNorm_eq (g : GluingData) (z : ℂ) : g.scaledLogNorm z = 1000 * logNorm z / g.depth := by
  unfold GluingData.scaledLogNorm GluingData.heightUnit; rw [div_div_eq_mul_div]; ring

lemma logNorm_le_depth_div_of_scaledLogNorm_le (g : GluingData) (hP : g.CutoffProfileProperties) (z : ℂ) (h : g.scaledLogNorm z ≤ 50) : logNorm z ≤ g.depth / 20 := by
  have hL := depth_pos g hP
  rw [scaledLogNorm_eq, div_le_iff₀ hL] at h; linarith

lemma scaledLogNorm_le_of_logNorm_le (g : GluingData) (hP : g.CutoffProfileProperties) (z : ℂ) (t : ℝ) (h : logNorm z ≤ t * g.depth) : g.scaledLogNorm z ≤ 1000 * t := by
  have hL := depth_pos g hP
  rw [scaledLogNorm_eq, div_le_iff₀ hL]; nlinarith

lemma le_scaledLogNorm_of_le_logNorm (g : GluingData) (hP : g.CutoffProfileProperties) (z : ℂ) (t : ℝ) (h : t * g.depth ≤ logNorm z) : 1000 * t ≤ g.scaledLogNorm z := by
  have hL := depth_pos g hP
  rw [scaledLogNorm_eq, le_div_iff₀ hL]; nlinarith

lemma false_of_neighborLogRadius_lt (g : GluingData) (hN : g.TubeNeighborProperties) (D : TubeFace) (j : Fin 3) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D)
    (hu : g.normalizedTubeChart D p ∈ g.setOfLogRadiusGe (-50)) (he : g.neighborOffset D j p.2 < 100)
    (hn : neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) < -50) : False := by
  obtain ⟨p', hp', heq⟩ := hN.exists_normalizedTubeChart_neighbor_eq D j p hp he
  obtain ⟨j', hj', hlr, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D (neighbor D j) (neighbor_ne D j).symm p hp p' hp' heq.symm
  obtain rfl := neighbor_inj D j j' hj'
  have := hu.2 (neighbor D j) p' hp' heq
  linarith

lemma expNegDepth_pos (g : GluingData) : 0 < g.expNegDepth := Real.exp_pos _

lemma le_logNorm_of_le_log_max_one (w : ℂ) (t : ℝ) (ht : 0 < t) (h : t ≤ Real.log (max 1 ‖w‖)) :
    t ≤ logNorm w := by
  rcases le_total ‖w‖ 1 with hw | hw
  · rw [max_eq_left hw, Real.log_one] at h; linarith
  · rwa [max_eq_right hw] at h

lemma relativeNormalSize_fromNormalized_of_horizontal (g : GluingData) (D : TubeFace) (hD : D = .horizontal ∨ D = .horizontalNegDeck) (p : ComplexTwoSpace) :
    relativeNormalSize g.params D (g.fromNormalized D p) = ‖p.1‖ * g.expNegDepth * max 1 ‖p.2‖ := by
  rcases hD with rfl | rfl <;>
    simp [relativeNormalSize, GluingData.fromNormalized, Complex.norm_real, abs_of_pos (expNegDepth_pos g)]

lemma le_logNorm_snd_of_horizontal_of_le_relativeNormalSize (g : GluingData) (hP : g.CutoffProfileProperties) (D : TubeFace) (hD : D = .horizontal ∨ D = .horizontalNegDeck) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0)
    (hρ : logNorm p.1 ≤ g.depth / 20) (hrel : Real.exp (-g.depth / 100) ≤ relativeNormalSize g.params D (g.fromNormalized D p)) :
    47 / 50 * g.depth ≤ logNorm p.2 := by
  have hL := depth_pos g hP
  rw [relativeNormalSize_fromNormalized_of_horizontal g D hD] at hrel
  have ha : 0 < ‖p.1‖ := norm_pos_iff.2 h1
  have hM : 0 < max 1 ‖p.2‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hpos : 0 < ‖p.1‖ * g.expNegDepth * max 1 ‖p.2‖ := by have := expNegDepth_pos g; positivity
  have hlog := (Real.le_log_iff_exp_le hpos).2 hrel
  rw [Real.log_mul (mul_pos ha (expNegDepth_pos g)).ne' hM.ne', Real.log_mul ha.ne' (expNegDepth_pos g).ne', GluingData.expNegDepth, Real.log_exp] at hlog
  have : logNorm p.1 = Real.log ‖p.1‖ := rfl
  exact le_logNorm_of_le_log_max_one p.2 _ (by positivity) (by linarith)

lemma norm_le_exp_of_logNorm_le (z : ℂ) (t : ℝ) (hz : z ≠ 0) (h : logNorm z ≤ t) : ‖z‖ ≤ Real.exp t :=
  (Real.log_le_iff_le_exp (norm_pos_iff.2 hz)).1 h

lemma exp_neg_le_one_div_hundred (x : ℝ) (hx : 99 ≤ x) : Real.exp (-x) ≤ 1 / 100 := by
  have h := Real.add_one_le_exp x
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (by norm_num)]
  linarith

lemma relativeNormalSize_fromNormalized_horizontalDeck (g : GluingData) (p : ComplexTwoSpace) :
    relativeNormalSize g.params .horizontalDeck (g.fromNormalized .horizontalDeck p) = ‖p.1‖ * g.expNegDepth ^ 3 / ‖cutoffOneSubAtThreePoints p.2‖ * max 1 ‖p.2‖ := by
  simp [relativeNormalSize, GluingData.fromNormalized, Complex.norm_real, abs_of_pos (expNegDepth_pos g)]

lemma logNorm_localCoordAtOne_le_of_horizontalDeck (g : GluingData) (hP : g.CutoffProfileProperties) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1)
    (hρ : logNorm p.1 ≤ g.depth / 20) (hrel : Real.exp (-g.depth / 100) ≤ relativeNormalSize g.params .horizontalDeck (g.fromNormalized .horizontalDeck p)) :
    logNorm (localCoordAtOne p.2) ≤ -(29 / 10) * g.depth := by
  have hL := depth_pos g hP
  have hL' := hP.depth_ge
  rw [relativeNormalSize_fromNormalized_horizontalDeck] at hrel
  set w := p.2 with hw
  have hw1 : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h3))
  have hP1 := (hP.norm_cutoffOneSub_comparable w h2).1
  have hPp : 0 < ‖cutoffOneSubAtThreePoints w‖ := by linarith
  have ha := norm_le_exp_of_logNorm_le p.1 _ h1 hρ
  have hM : 0 < max 1 ‖w‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  set ε := Real.exp (-(147 / 50) * g.depth) with hε
  have hεpos : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 / 100 := by
    have := exp_neg_le_one_div_hundred ((147 / 50) * g.depth) (by nlinarith); rw [hε]; convert this using 2; ring
  have key : ‖1 - w‖ ≤ 2 * ε * max 1 ‖w‖ := by
    have hq3 : g.expNegDepth ^ 3 = Real.exp (-3 * g.depth) := by rw [GluingData.expNegDepth, ← Real.exp_nat_mul]; ring_nf
    have e1 : Real.exp (-g.depth / 100) * ‖cutoffOneSubAtThreePoints w‖ ≤ ‖p.1‖ * g.expNegDepth ^ 3 * max 1 ‖w‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hPp] at hrel; linarith
    have e2 : ‖p.1‖ * g.expNegDepth ^ 3 * max 1 ‖w‖ ≤ Real.exp (g.depth / 20) * Real.exp (-3 * g.depth) * max 1 ‖w‖ := by
      rw [hq3]; gcongr
    have e3 : Real.exp (g.depth / 20) * Real.exp (-3 * g.depth) = Real.exp (-g.depth / 100) * ε := by
      rw [hε, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e3] at e2
    have : ‖cutoffOneSubAtThreePoints w‖ ≤ ε * max 1 ‖w‖ := by
      have := e1.trans e2
      rw [mul_assoc] at this
      exact le_of_mul_le_mul_left this (Real.exp_pos _)
    linarith
  have hw2 : ‖w‖ < 2 := by
    by_contra hc
    push Not at hc
    rw [max_eq_right (by linarith)] at key
    have : ‖w‖ - 1 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le w 1; rw [norm_sub_rev] at this; simpa using this
    nlinarith
  have key2 : ‖w - 1‖ ≤ 4 * ε := by
    rw [norm_sub_rev]
    have : max 1 ‖w‖ ≤ 2 := max_le (by norm_num) hw2.le
    nlinarith
  have hwp : 1 ≤ ‖w + 1‖ := by
    have : (2 : ℝ) - ‖w - 1‖ ≤ ‖w + 1‖ := by
      have h := norm_sub_norm_le (2 : ℂ) (1 - w)
      have e : (2 : ℂ) - (1 - w) = w + 1 := by ring
      rw [e, norm_sub_rev] at h; simpa using h
    linarith
  have hX : ‖localCoordAtOne w‖ ≤ 8 * ε := by
    unfold localCoordAtOne
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
    simp only [Complex.norm_ofNat]
    nlinarith
  have hX0 : localCoordAtOne w ≠ 0 := by
    unfold localCoordAtOne
    have : w + 1 ≠ 0 := fun h => by rw [h] at hwp; norm_num at hwp
    exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 h3)) this
  have hl : logNorm (localCoordAtOne w) ≤ Real.log (8 * ε) :=
    Real.log_le_log (norm_pos_iff.2 hX0) hX
  rw [Real.log_mul (by norm_num) hεpos.ne', hε, Real.log_exp] at hl
  have h8 : Real.log 8 ≤ 7 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8); linarith
  nlinarith

end MonopoleEquations.TubeStripMembership
