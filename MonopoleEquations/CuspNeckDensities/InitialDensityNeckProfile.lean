import MonopoleEquations.CuspNeckDensities.AdmissibleConstants
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

lemma latticePoint_re (l : ℝ) (j k : ℤ) : (rectangularLatticePoint l j k).re = j * l := by simp [rectangularLatticePoint]
lemma latticePoint_im (l : ℝ) (j k : ℤ) : (rectangularLatticePoint l j k).im = 2 * π * k := by simp [rectangularLatticePoint]; ring

section
variable [Fact TwoArtanhHalfProperties]

lemma abs_latticeReduce_re_le_and_abs_im_le {l : ℝ} (hl : 4 ≤ l) (z : ℂ) : |(latticeReduce l z).re| ≤ l / 2 ∧ |(latticeReduce l z).im| ≤ π :=
  ⟨((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce l hl z).1, ((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce l hl z).2.1⟩

lemma latticeReduce_add_latticePoint {l : ℝ} (hl : 4 ≤ l) (z : ℂ) (j k : ℤ) : latticeReduce l (z + rectangularLatticePoint l j k) = latticeReduce l z :=
  ((((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce l hl z).2.2 j k).2.2.1)

lemma latticeReduce_eq_sub_of_norm_sub_lt {l : ℝ} (hl : 4 ≤ l) {z : ℂ} {j k : ℤ} (h : ‖z - rectangularLatticePoint l j k‖ < 2) : latticeReduce l z = z - rectangularLatticePoint l j k := by
  obtain ⟨h1, h2⟩ := (((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce l hl z).2.2 j k).2.2.2 h
  simp [latticeReduce, h1, h2]

lemma latticeReduce_eq_self_of_norm_lt {l : ℝ} (hl : 4 ≤ l) {z : ℂ} (h : ‖z‖ < 2) : latticeReduce l z = z := by
  have := latticeReduce_eq_sub_of_norm_sub_lt hl (j := 0) (k := 0) (z := z) (by simpa [rectangularLatticePoint] using h)
  simpa [rectangularLatticePoint] using this

lemma eq_latticeReduce_add_latticePoint (l : ℝ) (z : ℂ) : z = latticeReduce l z + rectangularLatticePoint l (realLatticeIndex l z) (imagLatticeIndex z) := by simp [latticeReduce]

lemma initialDensity_of_onBubbleSide {c : ConstantChoice} {l t : ℝ} {W : ℂ} (h : OnBubbleSide l W) :
    initialDensity c l t W = basePotentialNeck c t (scaleOfModulus c l) (conj (twistCoordOfLog l (latticeReduce l W))) + 2 * logNorm (deriv (twistCoordOfLog l) (latticeReduce l W)) := by
  simp [initialDensity, h]

lemma initialDensity_of_not_onBubbleSide {c : ConstantChoice} {l t : ℝ} {W : ℂ} (h : ¬ OnBubbleSide l W) :
    initialDensity c l t W = c.basePotential (scaleOfModulus c l) .horizontalDeck (exp (latticeReduce l W)) + 2 * (latticeReduce l W).re := by
  simp [initialDensity, h]

theorem initialDensity_add_latticePoint_of_half_lt (P : LengthIndependentData) (hP : P.IsAdmissible) : ∀ l t, P.baseModulus / 2 < l → ∀ W j k, initialDensity P.constants l t (W + rectangularLatticePoint l j k) = initialDensity P.constants l t W := by
  intro l t hl W j k
  have hl4 : 4 ≤ l := by nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hP.twenty_le_initialDepth, hP.initialDepth_add_two_le_terminalDepth, hP.one_le_lengthOffset]
  have hB : OnBubbleSide l (W + rectangularLatticePoint l j k) ↔ OnBubbleSide l W := by simp only [OnBubbleSide, latticeReduce_add_latticePoint hl4]
  by_cases h : OnBubbleSide l W
  · rw [initialDensity_of_onBubbleSide h, initialDensity_of_onBubbleSide (hB.2 h), latticeReduce_add_latticePoint hl4]
  · rw [initialDensity_of_not_onBubbleSide h, initialDensity_of_not_onBubbleSide (fun h' => h (hB.1 h')), latticeReduce_add_latticePoint hl4]

lemma basePotential_horizontalDeck_exp_add_re_eq_neck {c : ConstantChoice} (hc : AdmissibleConstants c) (t : ℝ) {V : ℂ} (h : c.terminalDepth + 1 ≤ 2 * |V.re|) :
    c.basePotential t .horizontalDeck (exp V) + 2 * V.re = selfInteractionTerm c.lengthOffset t (2 * |V.re|) + farInteractionTerm c.lengthOffset t (2 * |V.re|) := by
  have hD : isVertical .horizontalDeck = false := rfl
  have hw : exp V ≠ 0 := Complex.exp_ne_zero V
  have hs3 : 0 < c.terminalDepth := by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]
  have hA : c.lengthOffset ≠ 0 := by linarith [hc.one_le_lengthOffset]
  have hlg : logNorm (exp V) = V.re := logNorm_exp V
  have h2 : c.neighbourDepth .horizontalDeck 2 (exp V) = 0 := neighbourDepth_two_eq_zero_of_two_le_abs_logNorm hc hD hw (by rw [hlg]; linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth])
  rcases le_or_gt 0 V.re with hr | hr
  · rw [abs_of_nonneg hr] at h ⊢
    have e1 : c.neighbourDepth .horizontalDeck 1 (exp V) = 2 * V.re := by rw [neighbourDepth_one_of_not_isVertical hD, hlg]; exact smoothRamp_eq_self_of_add_one_le (by linarith [hc.initialDepth_add_two_le_terminalDepth])
    have e0 : c.neighbourDepth .horizontalDeck 0 (exp V) = 0 := by rw [neighbourDepth_zero_of_not_isVertical hD, hlg]; exact smoothRamp_of_le (by linarith [hc.twenty_le_initialDepth])
    rw [basePotential_eq_of_single_active_end c hs3 hA t .horizontalDeck (exp V) 1 (by rw [e1]; linarith) (by
      intro j' hj'; fin_cases j'
      · exact e0
      · exact absurd rfl hj'
      · exact h2), pantsLogDensity_sub_pantsEndLogDensity_one hD hw, hlg, e1]
    simp [cornerInTriangle]; ring
  · rw [abs_of_neg hr] at h ⊢
    have e0 : c.neighbourDepth .horizontalDeck 0 (exp V) = 2 * -V.re := by
      rw [neighbourDepth_zero_of_not_isVertical hD, hlg, smoothRamp_eq_self_of_add_one_le (by linarith [hc.initialDepth_add_two_le_terminalDepth, hc.twenty_le_initialDepth])]; ring
    have e1 : c.neighbourDepth .horizontalDeck 1 (exp V) = 0 := by rw [neighbourDepth_one_of_not_isVertical hD, hlg]; exact smoothRamp_of_le (by linarith [hc.twenty_le_initialDepth])
    rw [basePotential_eq_of_single_active_end c hs3 hA t .horizontalDeck (exp V) 0 (by rw [e0]; linarith) (by
      intro j' hj'; fin_cases j'
      · exact absurd rfl hj'
      · exact e1
      · exact h2), pantsLogDensity_sub_pantsEndLogDensity_zero hD hw, hlg, e0]
    simp [cornerInTriangle]; ring

lemma eq_zero_or_eq_one_of_abs_sub_le_half {j : ℤ} {l x : ℝ} (hl : 0 < l) (h1 : -(l / 2) ≤ x - j * l) (h2 : x - j * l ≤ l / 2) (hx1 : 0 < x) (hx2 : x < l) :
    j = 0 ∨ j = 1 := by
  have a : (j : ℝ) < 1 + 1 := by
    by_contra h; push_neg at h; nlinarith [mul_le_mul_of_nonneg_right h hl.le]
  have b : (-1 : ℝ) < j := by
    by_contra h; push_neg at h; nlinarith [mul_le_mul_of_nonneg_right h hl.le]
  have a' : j < 2 := by exact_mod_cast (by linarith : (j : ℝ) < 2)
  have b' : -1 < j := by exact_mod_cast b
  omega

theorem initialDensity_eq_neckProfile [Fact ProfileFunctionProperties] (P : LengthIndependentData) (hP : P.IsAdmissible) : ∀ l t, P.baseModulus / 2 < l → ∀ W : ℂ, P.constants.terminalDepth + 1 ≤ 2 * W.re →
    2 * W.re ≤ 2 * l - (P.constants.terminalDepth + 1) →
    initialDensity P.constants l t W = selfInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l) (2 * W.re) + farInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l) (2 * W.re) := by
  intro l t hl W h1 h2
  have hc := admissibleConstants_of_isAdmissible P hP
  have hl4 : 4 ≤ l := by nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset]
  have hl0 : 0 < l := by linarith
  obtain ⟨hb, -⟩ := abs_latticeReduce_re_le_and_abs_im_le hl4 W
  have hd := eq_latticeReduce_add_latticePoint l W
  set V := latticeReduce l W
  set j := realLatticeIndex l W
  have hre : W.re = V.re + j * l := by
    conv_lhs => rw [hd]
    simp [latticePoint_re]
  have hj := eq_zero_or_eq_one_of_abs_sub_le_half (j := j) (x := W.re) hl0 (by rw [hre]; linarith [(abs_le.1 hb).1])
    (by rw [hre]; linarith [(abs_le.1 hb).2]) (by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]) (by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth])
  have hnb : ¬ OnBubbleSide l W := by
    intro hB
    have h3 : |V.re| < 1 / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm V) hB.1
    rw [abs_lt] at h3
    rcases hj with hj | hj <;> rw [hj] at hre <;> simp at hre <;> linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, h3.1, h3.2]
  rw [initialDensity_of_not_onBubbleSide hnb]
  rcases hj with hj | hj
  · rw [hj] at hre; simp at hre
    have hV : P.constants.terminalDepth + 1 ≤ 2 * |V.re| := by rw [abs_of_pos (by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth])]; linarith
    rw [basePotential_horizontalDeck_exp_add_re_eq_neck hc _ hV, abs_of_pos (by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]), ← hre]
  · rw [hj] at hre; simp at hre
    have hn : V.re < 0 := by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]
    have hV : P.constants.terminalDepth + 1 ≤ 2 * |V.re| := by rw [abs_of_neg hn]; linarith
    rw [basePotential_horizontalDeck_exp_add_re_eq_neck hc _ hV, abs_of_neg hn]
    have := selfInteractionTerm_add_farInteractionTerm_reflect (A := P.constants.lengthOffset) (l := l) (x := 2 * W.re) (Fact.out : ProfileFunctionProperties) (by linarith [hc.one_le_lengthOffset]) hl0
      (by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]) (by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth])
    rw [show 2 * -V.re = 2 * l - 2 * W.re by linarith]
    simpa [scaleOfModulus] using this

end
end MonopoleEquations.PeriodicInitialDensity
