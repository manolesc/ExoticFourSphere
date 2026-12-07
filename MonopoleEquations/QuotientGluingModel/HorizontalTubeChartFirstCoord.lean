import MonopoleEquations.QuotientGluingModel.RealBasePointBounds
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RealBasePointBounds
open MonopoleEquations.BubbleGluing

def tubeFirstCoordCorrection (k : Parameters) (P : ComplexTwoSpace) : ℂ := (k.cutoffNearOne P.2 : ℂ) * horizontalZCoord k P / 2

lemma horizontalTubeChart_fst (k : Parameters) (P : ComplexTwoSpace) : (horizontalTubeChart k P).1 = P.2 * (1 - tubeFirstCoordCorrection k P) := by
  simp only [horizontalTubeChart, tubeFirstCoordCorrection]

lemma norm_cutoffOneSub_le (hB : BasicCutoffProperties) (w : ℂ) : ‖cutoffOneSub w‖ ≤ 1 + ‖w‖ := by
  unfold cutoffOneSub
  have h1 := hB.smoothCutoff_mem_unitInterval (16 / normSq w)
  have h2 := hB.smoothCutoff_mem_unitInterval (16 * normSq w)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg w]

lemma norm_tubeFirstCoordCorrection_le (hB : BasicCutoffProperties) (k : Parameters) (hsm : k.IsSmall (1 / 1000)) (P : ComplexTwoSpace) (hP : P ∈ horizontalTubeDomain k) :
    ‖tubeFirstCoordCorrection k P‖ ≤ 1 / 4 := by
  obtain ⟨hc0, hc1, -, hdel⟩ := hsm
  by_cases hχ : k.cutoffNearOne P.2 = 0
  · simp [tubeFirstCoordCorrection, hχ]
  have hd : ‖P.2 - 1‖ < 3 / 2 * k.cutoffRadius := by
    by_contra h; exact hχ (hB.cutoffNearOne_eq_zero k P.2 hc0 (not_lt.1 h))
  have hχm : 0 ≤ k.cutoffNearOne P.2 ∧ k.cutoffNearOne P.2 ≤ 1 := hB.smoothCutoff_mem_unitInterval _
  have hv2 : ‖P.2‖ ≤ 2 := by
    have e : P.2 = (P.2 - 1) + 1 := by ring
    have := norm_add_le (P.2 - 1) 1
    rw [← e, norm_one] at this; linarith
  have hc4 : k.cutoffRadius ^ 4 ≤ 1 := pow_le_one₀ hc0.le (by linarith)
  have hn : ‖P.1‖ ≤ 1 / 1000 := by
    have h1 : ‖P.1‖ ≤ ‖P.1‖ * max 1 ‖P.2‖ :=
      le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)
    have h2 := hP.2.1
    unfold tubeRadius at h2
    nlinarith
  have hχn : ‖(k.cutoffNearOne P.2 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχm.1]; exact hχm.2
  have h1χ : ‖(1 : ℂ) - (k.cutoffNearOne P.2 : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hBH : ‖horizontalCoefficient k P.2‖ ≤ 8 := by
    unfold horizontalCoefficient
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hp := norm_cutoffOneSub_le hB P.2
    have h12 : ‖(1 : ℂ) - 2 * P.2‖ ≤ 5 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul]; norm_num; linarith
    have a1 : ‖(1 : ℂ) - (k.cutoffNearOne P.2 : ℂ)‖ * ‖cutoffOneSub P.2‖ ≤ 1 * 3 :=
      mul_le_mul h1χ (by linarith) (norm_nonneg _) (by norm_num)
    have a2 : ‖(k.cutoffNearOne P.2 : ℂ)‖ * ‖(1 : ℂ) - 2 * P.2‖ ≤ 1 * 5 :=
      mul_le_mul hχn h12 (norm_nonneg _) (by norm_num)
    linarith
  have hden : 1 ≤ ‖2 - P.1 * horizontalCoefficient k P.2‖ := by
    have e : (2 : ℂ) = (2 - P.1 * horizontalCoefficient k P.2) + P.1 * horizontalCoefficient k P.2 := by ring
    have := norm_add_le (2 - P.1 * horizontalCoefficient k P.2) (P.1 * horizontalCoefficient k P.2)
    rw [← e, norm_mul] at this
    have : ‖P.1‖ * ‖horizontalCoefficient k P.2‖ ≤ 1 / 1000 * 8 :=
      mul_le_mul hn hBH (norm_nonneg _) (by norm_num)
    norm_num at *; linarith
  have hz : ‖horizontalZCoord k P‖ ≤ 1 / 100 := by
    unfold horizontalZCoord
    rw [norm_div, div_le_iff₀ (by linarith), norm_mul, norm_mul]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]
    have : ‖P.2‖ * ‖P.1‖ ≤ 2 * (1 / 1000) := mul_le_mul hv2 hn (norm_nonneg _) (by norm_num)
    nlinarith
  unfold tubeFirstCoordCorrection
  rw [norm_div, norm_mul]
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this]
  have : ‖(k.cutoffNearOne P.2 : ℂ)‖ * ‖horizontalZCoord k P‖ ≤ 1 * (1 / 100) := mul_le_mul hχn hz (norm_nonneg _) (by norm_num)
  linarith

def secondCoordCorrectionReal (k : Parameters) (b : ℝ) : ℝ :=
  (1 - k.cutoffNearOne b) * ((1 - smoothCutoff (16 / (b * b))) - (1 - smoothCutoff (16 * (b * b))) * b) + k.cutoffNearOne b * (1 - 2 * b)

lemma tubeFirstCoordCorrection_ofReal (k : Parameters) (a b : ℝ) :
    tubeFirstCoordCorrection k ((a : ℂ), (b : ℂ)) = ((k.cutoffNearOne b * (4 * b * a / (2 - a * secondCoordCorrectionReal k b)) / 2 : ℝ) : ℂ) := by
  simp only [tubeFirstCoordCorrection, horizontalZCoord, horizontalCoefficient, cutoffOneSub, secondCoordCorrectionReal, Complex.normSq_ofReal]
  push_cast
  ring

lemma exists_horizontalTubeChart_fst_ofReal_eq (hB : BasicCutoffProperties) (k : Parameters) (hsm : k.IsSmall (1 / 1000)) (a b : ℝ)
    (hP : ((a : ℂ), (b : ℂ)) ∈ horizontalTubeDomain k) :
    ∃ r : ℝ, |r| ≤ 1 / 4 ∧ (horizontalTubeChart k ((a : ℂ), (b : ℂ))).1 = ((b * (1 - r) : ℝ) : ℂ) := by
  have h := norm_tubeFirstCoordCorrection_le hB k hsm _ hP
  rw [tubeFirstCoordCorrection_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
  refine ⟨_, h, ?_⟩
  rw [horizontalTubeChart_fst, tubeFirstCoordCorrection_ofReal]
  push_cast
  ring

lemma mul_one_sub_pos_of_abs_le (b r : ℝ) (hb : 0 < b) (hr : |r| ≤ 1 / 4) : 0 < b * (1 - r) := by
  have := (abs_le.1 hr).2
  exact mul_pos hb (by linarith)

variable {g : GluingData}

lemma normalizedTubeChart_horizontalDeck_fst (p : ComplexTwoSpace) : (g.normalizedTubeChart .horizontalDeck p).1 = (horizontalTubeChart g.params (g.fromNormalized .horizontalDeck p)).1 := by
  simp only [GluingData.normalizedTubeChart, tubeChart, Function.comp, deckInvolution]

lemma normalizedTubeChart_horizontalNeg_fst (p : ComplexTwoSpace) : (g.normalizedTubeChart .horizontalNeg p).1 = (-(horizontalTubeChart g.params (g.fromNormalized .horizontalNeg p)).1)⁻¹ := by
  simp only [GluingData.normalizedTubeChart, tubeChart, Function.comp, deckInvolution, negInversionSymmetry, inversionSymmetry, negationSymmetry]

lemma normalizedTubeChart_horizontalDeck_fst_of_cutoff_eq_zero (p : ComplexTwoSpace) (h : g.params.cutoffNearOne p.2 = 0) : (g.normalizedTubeChart .horizontalDeck p).1 = p.2 := by
  rw [normalizedTubeChart_horizontalDeck_fst, horizontalTubeChart_fst]
  simp [tubeFirstCoordCorrection, GluingData.fromNormalized, h]

end MonopoleEquations.RealBasePointBounds
