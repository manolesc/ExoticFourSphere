import MonopoleEquations.ControlledCharts.FoldingMaps
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartGluing
open MonopoleEquations MonopoleEquations.BubbleGluing

structure ConstantInequalities (c : ConstantChoice) : Prop where
  one_le_lengthOffset : 1 ≤ c.lengthOffset
  depthThreshold_pos : 0 < depthThreshold c.parameters
  two_mul_depthThreshold_add_two_le_initialDepth : 2 * depthThreshold c.parameters + 2 ≤ c.initialDepth
  initialDepth_le_terminalDepth : c.initialDepth ≤ c.terminalDepth
  horizontalNeg_endDepth_le_two_of_ne : ∀ w : ℂ, ∀ j j' : Fin 3, j ≠ j' → depthThreshold c.parameters ≤ endDepth .horizontalNeg j w → endDepth .horizontalNeg j' w ≤ 2

lemma smoothStep_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
lemma smoothStep_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h
lemma smoothRamp_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  unfold smoothRamp; rw [smoothStep_of_nonpos (by linarith)]; ring
lemma smoothRamp_of_add_one_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by
  unfold smoothRamp; rw [smoothStep_of_one_le (by linarith)]; ring

lemma selfInteractionTerm_zero {A t : ℝ} (hA : A ≠ 0) : selfInteractionTerm A t 0 = 0 := by
  simp [selfInteractionTerm, hA]
lemma farInteractionTerm_zero {A t : ℝ} : farInteractionTerm A t 0 = 0 := by
  simp [farInteractionTerm]

lemma endDepth_horizontalNeg_zero (w : ℂ) : endDepth .horizontalNeg 0 w = -2 * logNorm w := by simp [endDepth, isVertical]
lemma endDepth_horizontalNeg_one (w : ℂ) : endDepth .horizontalNeg 1 w = 2 * logNorm w := by simp [endDepth, isVertical]

lemma logNorm_inv (w : ℂ) : logNorm w⁻¹ = -logNorm w := by
  unfold logNorm; rw [norm_inv, Real.log_inv]

lemma pantsEndLogDensity_horizontalNeg {w : ℂ} (hw : w ≠ 0) : pantsEndLogDensity .horizontalNeg 0 w = pantsLogDensity w + 2 * logNorm w ∧ pantsEndLogDensity .horizontalNeg 1 w = pantsLogDensity w + 2 * logNorm w := by
  have e0 : endCoordinate .horizontalNeg 0 = fun w => w := by funext w; simp [endCoordinate, isVertical]
  have e1 : endCoordinate .horizontalNeg 1 = fun w => w⁻¹ := by funext w; simp [endCoordinate, isVertical]
  constructor
  · unfold pantsEndLogDensity; rw [e0, deriv_id'', one_div, logNorm_inv]; ring
  · unfold pantsEndLogDensity; rw [e1, deriv_inv]
    have : -(w ^ 2)⁻¹ / w⁻¹ = -w⁻¹ := by field_simp
    rw [this]
    unfold logNorm; rw [norm_neg, norm_inv, Real.log_inv]; ring

section
variable {c : ConstantChoice} (hc : ConstantInequalities c)
include hc

lemma two_le_initialDepth : 2 ≤ c.initialDepth := by have := hc.depthThreshold_pos; have := hc.two_mul_depthThreshold_add_two_le_initialDepth; linarith

lemma neighbourDepth_horizontalNeg_of_lt_logNorm {w : ℂ} (hw : c.terminalDepth + 1 < logNorm w) :
    c.neighbourDepth .horizontalNeg 0 w = 0 ∧ c.neighbourDepth .horizontalNeg 1 w = 2 * logNorm w ∧ c.neighbourDepth .horizontalNeg 2 w = 0 := by
  have h2 := two_le_initialDepth hc
  have h3 := hc.initialDepth_le_terminalDepth
  refine ⟨?_, ?_, ?_⟩
  · unfold ConstantChoice.neighbourDepth; rw [endDepth_horizontalNeg_zero]; exact smoothRamp_of_le (by linarith)
  · unfold ConstantChoice.neighbourDepth; rw [endDepth_horizontalNeg_one]; exact smoothRamp_of_add_one_le (by linarith)
  · unfold ConstantChoice.neighbourDepth
    have := hc.horizontalNeg_endDepth_le_two_of_ne w 1 2 (by decide) (by rw [endDepth_horizontalNeg_one]; have := hc.two_mul_depthThreshold_add_two_le_initialDepth; linarith)
    exact smoothRamp_of_le (by linarith)

lemma neighbourDepth_horizontalNeg_of_logNorm_lt {w : ℂ} (hw : logNorm w < -(c.terminalDepth + 1)) :
    c.neighbourDepth .horizontalNeg 0 w = -2 * logNorm w ∧ c.neighbourDepth .horizontalNeg 1 w = 0 ∧ c.neighbourDepth .horizontalNeg 2 w = 0 := by
  have h2 := two_le_initialDepth hc
  have h3 := hc.initialDepth_le_terminalDepth
  refine ⟨?_, ?_, ?_⟩
  · unfold ConstantChoice.neighbourDepth; rw [endDepth_horizontalNeg_zero]; exact smoothRamp_of_add_one_le (by linarith)
  · unfold ConstantChoice.neighbourDepth; rw [endDepth_horizontalNeg_one]; exact smoothRamp_of_le (by linarith)
  · unfold ConstantChoice.neighbourDepth
    have := hc.horizontalNeg_endDepth_le_two_of_ne w 0 2 (by decide) (by rw [endDepth_horizontalNeg_zero]; have := hc.two_mul_depthThreshold_add_two_le_initialDepth; linarith)
    exact smoothRamp_of_le (by linarith)

lemma triangularEndDepthSum_horizontalNeg_of_lt_logNorm {w : ℂ} (hw : c.terminalDepth + 1 < logNorm w) : c.triangularEndDepthSum .horizontalNeg w = 2 * logNorm w := by
  obtain ⟨e0, e1, -⟩ := neighbourDepth_horizontalNeg_of_lt_logNorm hc hw
  simp [ConstantChoice.triangularEndDepthSum, Fin.sum_univ_three, cornerInTriangle, e0, e1]

lemma triangularEndDepthSum_horizontalNeg_of_logNorm_lt {w : ℂ} (hw : logNorm w < -(c.terminalDepth + 1)) : c.triangularEndDepthSum .horizontalNeg w = -2 * logNorm w := by
  obtain ⟨e0, e1, -⟩ := neighbourDepth_horizontalNeg_of_logNorm_lt hc hw
  simp [ConstantChoice.triangularEndDepthSum, Fin.sum_univ_three, cornerInTriangle, e0, e1]

lemma tubeLogWeight_horizontalNeg_of_lt_logNorm_snd {p : ComplexTwoSpace} (hw : c.terminalDepth + 1 < logNorm p.2) : tubeLogWeight c.initialDepth .horizontalNeg p = -logNorm p.1 - logNorm p.2 := by
  have h2 := two_le_initialDepth hc
  have h3 := hc.initialDepth_le_terminalDepth
  have : smoothRamp c.initialDepth (2 * logNorm p.2) = 2 * logNorm p.2 := smoothRamp_of_add_one_le (by linarith)
  simp [tubeLogWeight, rampedDepthCorrection, faceMultiplicity, isVertical, endDepth_horizontalNeg_one, this]
  ring

lemma tubeLogWeight_horizontalNeg_of_logNorm_snd_lt {p : ComplexTwoSpace} (hw : logNorm p.2 < -(c.terminalDepth + 1)) : tubeLogWeight c.initialDepth .horizontalNeg p = -logNorm p.1 := by
  have h2 := two_le_initialDepth hc
  have h3 := hc.initialDepth_le_terminalDepth
  have : smoothRamp c.initialDepth (2 * logNorm p.2) = 0 := smoothRamp_of_le (by linarith)
  simp [tubeLogWeight, rampedDepthCorrection, faceMultiplicity, isVertical, endDepth_horizontalNeg_one, this]

lemma basePotential_horizontalNeg_of_lt_logNorm (t : ℝ) {w : ℂ} (hw0 : w ≠ 0) (hw : c.terminalDepth + 1 < logNorm w) :
    c.basePotential t .horizontalNeg w = -2 * logNorm w + selfInteractionTerm c.lengthOffset t (2 * logNorm w) := by
  obtain ⟨e0, e1, e2⟩ := neighbourDepth_horizontalNeg_of_lt_logNorm hc hw
  have hA : c.lengthOffset ≠ 0 := by have := hc.one_le_lengthOffset; positivity
  have h2 := two_le_initialDepth hc
  have h3 := hc.initialDepth_le_terminalDepth
  have z : smoothStep (0 - c.terminalDepth) = 0 := smoothStep_of_nonpos (by linarith)
  have o : smoothStep (2 * logNorm w - c.terminalDepth) = 1 := smoothStep_of_one_le (by linarith)
  simp only [ConstantChoice.basePotential, Fin.sum_univ_three, cornerInTriangle, e0, e1, e2, z, o, (pantsEndLogDensity_horizontalNeg hw0).2, selfInteractionTerm_zero hA, farInteractionTerm_zero]
  simp
  ring

lemma basePotential_horizontalNeg_of_logNorm_lt (t : ℝ) {w : ℂ} (hw0 : w ≠ 0) (hw : logNorm w < -(c.terminalDepth + 1)) :
    c.basePotential t .horizontalNeg w = -2 * logNorm w + selfInteractionTerm c.lengthOffset t (-2 * logNorm w) := by
  obtain ⟨e0, e1, e2⟩ := neighbourDepth_horizontalNeg_of_logNorm_lt hc hw
  have hA : c.lengthOffset ≠ 0 := by have := hc.one_le_lengthOffset; positivity
  have h2 := two_le_initialDepth hc
  have h3 := hc.initialDepth_le_terminalDepth
  have z : smoothStep (0 - c.terminalDepth) = 0 := smoothStep_of_nonpos (by linarith)
  have o : smoothStep (-2 * logNorm w - c.terminalDepth) = 1 := smoothStep_of_one_le (by linarith)
  simp only [ConstantChoice.basePotential, Fin.sum_univ_three, cornerInTriangle, e0, e1, e2, z, o, (pantsEndLogDensity_horizontalNeg hw0).1, selfInteractionTerm_zero hA, farInteractionTerm_zero]
  simp
  ring
end

end MonopoleEquations.FoldChartGluing
