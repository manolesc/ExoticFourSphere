import MonopoleEquations.CuspNeckDensities.PunctureRatioBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PunctureLocalCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses

def scaledLocalCoordExp (l : ℝ) (W : ℂ) : ℂ := ((Real.exp (2 * l) : ℝ) : ℂ) * localCoordAtOne (exp W)

lemma twistCoordOfLog_eq (l : ℝ) (W : ℂ) : twistCoordOfLog l W = twistCoordinate (scaledLocalCoordExp l W) := rfl

lemma ofReal_exp_two_mul_ne_zero (l : ℝ) : ((Real.exp (2 * l) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'

lemma two_mul_scaledLocalCoordExp_sub_one (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) (W : ℂ) :
    2 * scaledLocalCoordExp l W - 1 = 2 * ((Real.exp (2 * l) : ℝ) : ℂ) * (localCoordAtOne (exp W) - localCoordAtOne (exp ((puncturePos l : ℝ) : ℂ))) := by
  rw [localCoordAtOne_exp_puncturePos h l hl]; unfold scaledLocalCoordExp; have := exp_two_mul_mul_exp_neg_two_mul l; push_cast at this ⊢; linear_combination this

lemma two_mul_scaledLocalCoordExp_add_one (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) (W : ℂ) :
    2 * scaledLocalCoordExp l W + 1 = 2 * ((Real.exp (2 * l) : ℝ) : ℂ) * (localCoordAtOne (exp W) - localCoordAtOne (exp (-((puncturePos l : ℝ) : ℂ)))) := by
  rw [localCoordAtOne_exp_neg_puncturePos h l hl]; unfold scaledLocalCoordExp; have := exp_two_mul_mul_exp_neg_two_mul l; push_cast at this ⊢; linear_combination (-1 : ℂ) * this

lemma norm_puncturePos_lt_three (l : ℝ) (hl : 10 < l) : ‖((puncturePos l : ℝ) : ℂ)‖ < 3 := by
  rw [norm_puncturePos l hl]; linarith [(puncturePos_pos_and_le l hl).2]

lemma two_mul_scaledLocalCoordExp_add_one_eq_zero_iff (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) {W : ℂ} (hW : ‖W‖ < 3) :
    2 * scaledLocalCoordExp l W + 1 = 0 ↔ W = -((puncturePos l : ℝ) : ℂ) := by
  rw [two_mul_scaledLocalCoordExp_add_one h l hl]
  constructor
  · intro e
    have : localCoordAtOne (exp W) - localCoordAtOne (exp (-((puncturePos l : ℝ) : ℂ))) = 0 :=
      (mul_eq_zero.1 e).resolve_left (mul_ne_zero two_ne_zero (ofReal_exp_two_mul_ne_zero l))
    exact eq_of_localCoordAtOne_exp_eq h hW (by rw [norm_neg]; exact norm_puncturePos_lt_three l hl) (sub_eq_zero.1 this)
  · rintro rfl; simp

lemma two_mul_scaledLocalCoordExp_sub_one_eq_zero_iff (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) {W : ℂ} (hW : ‖W‖ < 3) :
    2 * scaledLocalCoordExp l W - 1 = 0 ↔ W = ((puncturePos l : ℝ) : ℂ) := by
  rw [two_mul_scaledLocalCoordExp_sub_one h l hl]
  constructor
  · intro e
    have : localCoordAtOne (exp W) - localCoordAtOne (exp ((puncturePos l : ℝ) : ℂ)) = 0 :=
      (mul_eq_zero.1 e).resolve_left (mul_ne_zero two_ne_zero (ofReal_exp_two_mul_ne_zero l))
    exact eq_of_localCoordAtOne_exp_eq h hW (norm_puncturePos_lt_three l hl) (sub_eq_zero.1 this)
  · rintro rfl; simp

lemma localCoordAtOne_one : localCoordAtOne 1 = 0 := by simp [localCoordAtOne_eq]

lemma scaledLocalCoordExp_eq_zero_iff (h : TwoArtanhHalfProperties) (l : ℝ) {W : ℂ} (hW : ‖W‖ < 3) : scaledLocalCoordExp l W = 0 ↔ W = 0 := by
  constructor
  · intro e
    have : localCoordAtOne (exp W) = localCoordAtOne (exp 0) := by
      rw [exp_zero, localCoordAtOne_one]; unfold scaledLocalCoordExp at e; exact (mul_eq_zero.1 e).resolve_left (ofReal_exp_two_mul_ne_zero l)
    exact eq_of_localCoordAtOne_exp_eq h hW (by simp) this
  · rintro rfl; unfold scaledLocalCoordExp; rw [exp_zero, localCoordAtOne_one, mul_zero]

lemma hasDerivAt_twistCoordinate {η : ℂ} (hne : 2 * η + 1 ≠ 0) : HasDerivAt twistCoordinate (4 / (2 * η + 1) ^ 2) η := by
  have h1 : HasDerivAt (fun x : ℂ => 2 * x - 1) 2 η := by
    simpa using ((hasDerivAt_id η).const_mul (2 : ℂ)).sub_const 1
  have h2 : HasDerivAt (fun x : ℂ => 2 * x + 1) 2 η := by
    simpa using ((hasDerivAt_id η).const_mul (2 : ℂ)).add_const 1
  have h3 := h1.div h2 hne
  have e : (2 * (2 * η + 1) - (2 * η - 1) * 2) / (2 * η + 1) ^ 2 = 4 / (2 * η + 1) ^ 2 := by ring
  rw [e] at h3
  exact h3

lemma analyticAt_twistCoordinate {η : ℂ} (hne : 2 * η + 1 ≠ 0) : AnalyticAt ℂ twistCoordinate η := by
  show AnalyticAt ℂ (fun x : ℂ => (2 * x - 1) / (2 * x + 1)) η
  exact ((analyticAt_const.mul analyticAt_id).sub analyticAt_const).div
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const) hne

lemma analyticAt_twistCoordOfLog_and_deriv_ne_zero (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) (W : ℂ) (hW : ‖W‖ < 2) (hp : W ≠ -((puncturePos l : ℝ) : ℂ)) :
    AnalyticAt ℂ (twistCoordOfLog l) W ∧ deriv (twistCoordOfLog l) W ≠ 0 := by
  have hW3 : ‖W‖ < 3 := by linarith
  have hne : 2 * scaledLocalCoordExp l W + 1 ≠ 0 := fun e => hp ((two_mul_scaledLocalCoordExp_add_one_eq_zero_iff h l hl hW3).1 e)
  obtain ⟨hz, hz'⟩ := (h.twoArtanhHalf_localCoord_exp W hW3).2
  have hg : AnalyticAt ℂ (fun y => ((Real.exp (2 * l) : ℝ) : ℂ) * localCoordAtOne (exp y)) W := analyticAt_const.mul hz
  have hgd : HasDerivAt (fun y => ((Real.exp (2 * l) : ℝ) : ℂ) * localCoordAtOne (exp y))
      (((Real.exp (2 * l) : ℝ) : ℂ) * deriv (fun y => localCoordAtOne (exp y)) W) W :=
    hz.differentiableAt.hasDerivAt.const_mul _
  have hvd := (hasDerivAt_twistCoordinate hne).comp W hgd
  constructor
  · exact (analyticAt_twistCoordinate hne).comp hg
  · have e : twistCoordOfLog l = twistCoordinate ∘ scaledLocalCoordExp l := rfl
    rw [e, hvd.deriv]
    exact mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 hne)) (mul_ne_zero (ofReal_exp_two_mul_ne_zero l) hz')

lemma twistCoordinate_sub_one {η : ℂ} (hne : 2 * η + 1 ≠ 0) : twistCoordinate η - 1 = -2 / (2 * η + 1) := by
  unfold twistCoordinate; field_simp; ring
lemma twistCoordinate_add_one {η : ℂ} (hne : 2 * η + 1 ≠ 0) : twistCoordinate η + 1 = 4 * η / (2 * η + 1) := by
  unfold twistCoordinate; field_simp; ring

lemma localCoordAtOne_twistCoordinate {η : ℂ} (hne : 2 * η + 1 ≠ 0) (h0 : η ≠ 0) : localCoordAtOne (twistCoordinate η) = -1 / η := by
  rw [localCoordAtOne_eq, twistCoordinate_sub_one hne, twistCoordinate_add_one hne]; field_simp; ring

lemma twistCoordOfLog_properties_of_norm_lt_two (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) (W : ℂ) (hW : ‖W‖ < 2) (hp : W ≠ -((puncturePos l : ℝ) : ℂ)) :
    twistCoordOfLog l W ≠ 1 ∧ (twistCoordOfLog l W = 0 ↔ W = ((puncturePos l : ℝ) : ℂ)) ∧
    (W ≠ 0 → localCoordAtOne (twistCoordOfLog l W) * localCoordAtOne (exp W) = -((Real.exp (-(2 * l)) : ℝ) : ℂ)) := by
  have hW3 : ‖W‖ < 3 := by linarith
  have hne : 2 * scaledLocalCoordExp l W + 1 ≠ 0 := fun e => hp ((two_mul_scaledLocalCoordExp_add_one_eq_zero_iff h l hl hW3).1 e)
  refine ⟨?_, ?_, ?_⟩
  · rw [twistCoordOfLog_eq]; unfold twistCoordinate; rw [Ne, div_eq_one_iff_eq hne]; intro e
    have : (2 : ℂ) = 0 := by linear_combination -e
    exact two_ne_zero this
  · rw [twistCoordOfLog_eq]; unfold twistCoordinate; rw [div_eq_zero_iff, ← two_mul_scaledLocalCoordExp_sub_one_eq_zero_iff h l hl hW3]
    constructor
    · rintro (e | e)
      · exact e
      · exact absurd e hne
    · intro e; exact Or.inl e
  · intro h0
    have he0 : scaledLocalCoordExp l W ≠ 0 := fun e => h0 ((scaledLocalCoordExp_eq_zero_iff h l hW3).1 e)
    have hz0 : localCoordAtOne (exp W) ≠ 0 := by intro e; apply he0; unfold scaledLocalCoordExp; rw [e, mul_zero]
    rw [twistCoordOfLog_eq, localCoordAtOne_twistCoordinate hne he0]
    unfold scaledLocalCoordExp
    have hc := exp_two_mul_mul_exp_neg_two_mul l
    have hinv : ((Real.exp (-(2 * l)) : ℝ) : ℂ) = (((Real.exp (2 * l) : ℝ) : ℂ))⁻¹ :=
      (inv_eq_of_mul_eq_one_right hc).symm
    rw [hinv]
    have := ofReal_exp_two_mul_ne_zero l
    field_simp

lemma injOn_twistCoordOfLog (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) :
    InjOn (twistCoordOfLog l) {W | ‖W‖ < 2 ∧ W ≠ -((puncturePos l : ℝ) : ℂ)} := by
  intro W1 hW1 W2 hW2 e
  have h13 : ‖W1‖ < 3 := by linarith [hW1.1]
  have h23 : ‖W2‖ < 3 := by linarith [hW2.1]
  have d1 : 2 * scaledLocalCoordExp l W1 + 1 ≠ 0 := fun e' => hW1.2 ((two_mul_scaledLocalCoordExp_add_one_eq_zero_iff h l hl h13).1 e')
  have d2 : 2 * scaledLocalCoordExp l W2 + 1 ≠ 0 := fun e' => hW2.2 ((two_mul_scaledLocalCoordExp_add_one_eq_zero_iff h l hl h23).1 e')
  rw [twistCoordOfLog_eq, twistCoordOfLog_eq] at e; unfold twistCoordinate at e; rw [div_eq_div_iff d1 d2] at e
  have h3 : scaledLocalCoordExp l W1 = scaledLocalCoordExp l W2 := by linear_combination e / 4
  unfold scaledLocalCoordExp at h3
  exact eq_of_localCoordAtOne_exp_eq h h13 h23 (mul_left_cancel₀ (ofReal_exp_two_mul_ne_zero l) h3)

lemma twistCoordOfLog_neg_and_conj (h : TwoArtanhHalfProperties) (l : ℝ) (W : ℂ) :
    twistCoordOfLog l (-W) = (twistCoordOfLog l W)⁻¹ ∧ twistCoordOfLog l (conj W) = conj (twistCoordOfLog l W) := by
  constructor
  · rw [twistCoordOfLog_eq, twistCoordOfLog_eq]; unfold scaledLocalCoordExp; rw [(h.localCoord_exp_neg_and_conj W).1]; unfold twistCoordinate; rw [inv_div]
    rw [show 2 * (((Real.exp (2 * l) : ℝ) : ℂ) * -localCoordAtOne (exp W)) - 1 =
        -(2 * (((Real.exp (2 * l) : ℝ) : ℂ) * localCoordAtOne (exp W)) + 1) by ring,
      show 2 * (((Real.exp (2 * l) : ℝ) : ℂ) * -localCoordAtOne (exp W)) + 1 =
        -(2 * (((Real.exp (2 * l) : ℝ) : ℂ) * localCoordAtOne (exp W)) - 1) by ring, neg_div_neg_eq]
  · rw [twistCoordOfLog_eq, twistCoordOfLog_eq]; unfold scaledLocalCoordExp; rw [(h.localCoord_exp_neg_and_conj W).2]; unfold twistCoordinate
    rw [map_div₀, map_sub, map_add, map_mul, map_mul, conj_ofReal, map_one, map_ofNat]

end MonopoleEquations.PunctureLocalCoordinates
