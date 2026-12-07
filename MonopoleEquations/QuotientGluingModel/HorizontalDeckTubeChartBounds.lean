import MonopoleEquations.QuotientGluingModel.HorizontalDeckFamilyParamConnected
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace HorizontalDeckPairFamily
open BubbleGluing

variable {g : GluingData}

lemma normalizedTubeChart_horizontalDeck_fst (p : ComplexTwoSpace) : (g.normalizedTubeChart .horizontalDeck p).1 =
    (g.fromNormalized .horizontalDeck p).2 * (1 - (g.params.cutoffNearOne (g.fromNormalized .horizontalDeck p).2 : ℂ) * horizontalZCoord g.params (g.fromNormalized .horizontalDeck p) / 2) := rfl

lemma fromNormalized_horizontalDeck_snd (p : ComplexTwoSpace) : (g.fromNormalized .horizontalDeck p).2 = p.2 := rfl

lemma norm_cutoffOneSub_le (hA : BasicCutoffProperties) (w : ℂ) : ‖cutoffOneSub w‖ ≤ 1 + ‖w‖ := by
  unfold cutoffOneSub
  have h1 := hA.smoothCutoff_mem_unitInterval (16 / normSq w)
  have h2 := hA.smoothCutoff_mem_unitInterval (16 * normSq w)
  have a : ‖(((1 - smoothCutoff (16 / normSq w)) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have b : ‖(((1 - smoothCutoff (16 * normSq w)) : ℝ) : ℂ) * w‖ ≤ ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [abs_le]; constructor <;> linarith)
  linarith [norm_sub_le (((1 - smoothCutoff (16 / normSq w)) : ℝ) : ℂ) ((((1 - smoothCutoff (16 * normSq w)) : ℝ) : ℂ) * w)]

lemma norm_horizontalCoefficient_le (hA : BasicCutoffProperties) (w : ℂ) : ‖horizontalCoefficient g.params w‖ ≤ 1 + 2 * ‖w‖ := by
  unfold horizontalCoefficient
  have hc := hA.smoothCutoff_mem_unitInterval (normSq (w - 1) / g.params.cutoffRadius ^ 2)
  have hχ : 0 ≤ g.params.cutoffNearOne w ∧ g.params.cutoffNearOne w ≤ 1 := hc
  have e1 : ((1 : ℂ) - (g.params.cutoffNearOne w : ℂ)) = ((1 - g.params.cutoffNearOne w : ℝ) : ℂ) := by push_cast; ring
  rw [e1]
  have a : ‖((1 - g.params.cutoffNearOne w : ℝ) : ℂ) * cutoffOneSub w‖ ≤ (1 - g.params.cutoffNearOne w) * (1 + 2 * ‖w‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left ((norm_cutoffOneSub_le hA w).trans (by linarith [norm_nonneg w])) (by linarith)
  have b : ‖(g.params.cutoffNearOne w : ℂ) * (1 - 2 * w)‖ ≤ g.params.cutoffNearOne w * (1 + 2 * ‖w‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχ.1]
    apply mul_le_mul_of_nonneg_left _ hχ.1
    have := norm_sub_le (1 : ℂ) (2 * w)
    rw [norm_one, norm_mul] at this; norm_num at this; linarith
  have := norm_add_le (((1 - g.params.cutoffNearOne w : ℝ) : ℂ) * cutoffOneSub w) ((g.params.cutoffNearOne w : ℂ) * (1 - 2 * w))
  nlinarith

lemma tubeRadius_pos_and_lt (hk : TubeAtlas g.params) : 0 < tubeRadius g.params ∧ tubeRadius g.params < 1 / 1000 := by
  obtain ⟨hc0, hc1, -, hT⟩ := hk.isSmall
  refine ⟨Real.exp_pos _, ?_⟩
  have : g.params.cutoffRadius ^ 4 < 1 := pow_lt_one₀ hc0.le (by linarith) (by norm_num)
  unfold tubeRadius; linarith

lemma norm_normalizedTubeChart_fst_sub_le (hk : TubeAtlas g.params) (hA : BasicCutoffProperties) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) :
    ‖(g.normalizedTubeChart .horizontalDeck p).1 - p.2‖ ≤ ‖p.2‖ / 4 := by
  rw [normalizedTubeChart_horizontalDeck_fst, fromNormalized_horizontalDeck_snd]
  obtain ⟨-, -, hd⟩ := hp
  obtain ⟨hn0, hnl, -, -⟩ := hd
  set n := g.fromNormalized .horizontalDeck p with hndef
  have hn2 : n.2 = p.2 := rfl
  rw [hn2] at hnl
  set w := p.2
  have hδ := tubeRadius_pos_and_lt hk
  have hm1 : ‖n.1‖ ≤ ‖n.1‖ * max 1 ‖w‖ := le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)
  have hm2 : ‖n.1‖ * ‖w‖ ≤ ‖n.1‖ * max 1 ‖w‖ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
  have hBH := norm_horizontalCoefficient_le (g := g) hA w
  have hnB : ‖n.1 * horizontalCoefficient g.params w‖ ≤ 3 * tubeRadius g.params := by
    rw [norm_mul]
    have := mul_le_mul_of_nonneg_left hBH (norm_nonneg n.1)
    have e : ‖n.1‖ * (1 + 2 * ‖w‖) = ‖n.1‖ + 2 * (‖n.1‖ * ‖w‖) := by ring
    linarith
  have hden : 1 ≤ ‖2 - n.1 * horizontalCoefficient g.params w‖ := by
    have := norm_sub_norm_le (2 : ℂ) (n.1 * horizontalCoefficient g.params w)
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2] at this; linarith
  have hz : ‖horizontalZCoord g.params n‖ ≤ 1 / 2 := by
    unfold horizontalZCoord
    rw [hn2, norm_div, div_le_iff₀ (by linarith)]
    have : ‖4 * w * n.1‖ ≤ 4 * tubeRadius g.params := by
      rw [norm_mul, norm_mul]; norm_num; nlinarith
    nlinarith
  have hχ : 0 ≤ g.params.cutoffNearOne w ∧ g.params.cutoffNearOne w ≤ 1 := hA.smoothCutoff_mem_unitInterval _
  have e : w * (1 - (g.params.cutoffNearOne w : ℂ) * horizontalZCoord g.params n / 2) - w = -(w * ((g.params.cutoffNearOne w : ℂ) * horizontalZCoord g.params n / 2)) := by
    ring
  rw [e, norm_neg, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hχ.1]
  norm_num
  have : g.params.cutoffNearOne w * ‖horizontalZCoord g.params n‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (horizontalZCoord g.params n)]
  nlinarith [norm_nonneg w]

lemma re_exp_mul_conj_exp_eq_norm_mul_norm (a b θ : ℝ) : (exp (a + θ * I) * conj (exp (b + θ * I))).re =
    ‖exp (a + θ * I)‖ * ‖exp (b + θ * I)‖ := by
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, re_exp_add_mul_I, re_exp_add_mul_I, im_exp_add_mul_I, im_exp_add_mul_I,
    Complex.norm_exp, Complex.norm_exp]
  simp
  linear_combination (Real.exp a * Real.exp b) * Real.sin_sq_add_cos_sq θ

lemma div_mem_slitPlane_of_norm_sub_le {x x' w w' : ℂ} (hx : ‖x - w‖ ≤ ‖w‖ / 4) (hx' : ‖x' - w'‖ ≤ ‖w'‖ / 4)
    (hw : w ≠ 0) (hw' : w' ≠ 0) (hr : (w' * conj w).re = ‖w'‖ * ‖w‖) : x' / x ∈ slitPlane := by
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hx0 : x ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg] at hx; linarith
  have e : x' * conj x = w' * conj w + (w' * conj (x - w) + (x' - w') * conj w +
      (x' - w') * conj (x - w)) := by simp only [map_sub]; ring
  have hb : ‖w' * conj (x - w) + (x' - w') * conj w + (x' - w') * conj (x - w)‖ ≤
      ‖w'‖ * ‖w‖ * (9 / 16) := by
    have n1 := norm_add₃_le (a := w' * conj (x - w)) (b := (x' - w') * conj w)
      (c := (x' - w') * conj (x - w))
    simp only [norm_mul, Complex.norm_conj] at n1
    have a1 := mul_le_mul_of_nonneg_left hx (norm_nonneg w')
    have a2 := mul_le_mul_of_nonneg_right hx' (norm_nonneg w)
    have a3 := mul_le_mul hx' hx (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg w', norm_nonneg w]
  have hre : 0 < (x' * conj x).re := by
    rw [e, Complex.add_re, hr]
    have := Complex.abs_re_le_norm (w' * conj (x - w) + (x' - w') * conj w +
      (x' - w') * conj (x - w))
    rw [abs_le] at this
    have hw'p : 0 < ‖w'‖ := norm_pos_iff.mpr hw'
    nlinarith [mul_pos hw'p hwp]
  rw [Complex.mem_slitPlane_iff]; left
  have : (x' / x).re = (x' * conj x).re / Complex.normSq x := by
    rw [Complex.div_re]; simp [Complex.mul_re]; ring
  rw [this]; exact div_pos hre (Complex.normSq_pos.mpr hx0)

lemma ne_zero_of_norm_sub_le_norm_div_four {x w : ℂ} (hx : ‖x - w‖ ≤ ‖w‖ / 4) (hw : w ≠ 0) : x ≠ 0 := by
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  intro h; rw [h, zero_sub, norm_neg] at hx; linarith

end HorizontalDeckPairFamily
end MonopoleEquations
