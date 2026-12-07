import MonopoleEquations.AreaEstimates.SmoothRampCuspDepth
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckGluingCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem exp_neg_two_mul_le_of_lt {L : ℝ} (hL : 10 < L) : Real.exp (-(2 * L)) ≤ 1 / 20 := by
  have h1 : Real.exp (-(2 * L)) * Real.exp (2 * L) = 1 := by rw [← Real.exp_add]; simp
  have h2 := Real.add_one_le_exp (2 * L)
  have h3 := Real.exp_pos (-(2 * L))
  nlinarith

theorem expNegDepth_sq (g : GluingData) : (g.expNegDepth : ℂ) ^ 2 = 2 * ((Real.exp (-(2 * g.depth)) / 2 : ℝ) : ℂ) := by
  have : g.expNegDepth ^ 2 = Real.exp (-(2 * g.depth)) := by
    rw [GluingData.expNegDepth, sq, ← Real.exp_add]; ring_nf
  rw [← Complex.ofReal_pow, this]; push_cast; ring

theorem norm_puncturePos_le [Fact PunctureEstimatesHold] {L : ℝ} (hL : 10 < L) : ‖(puncturePos L : ℂ)‖ ≤ 1 / 20 ∧ ‖-(puncturePos L : ℂ)‖ ≤ 1 / 20 := by
  have P := ((Fact.out : PunctureEstimatesHold) L hL).puncturePos_bounds
  have e := exp_neg_two_mul_le_of_lt hL
  have hp : 0 ≤ puncturePos L := le_trans (by positivity) P.1
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hp]; exact ⟨by linarith, by linarith⟩

theorem two_mul_localCoordAtOne_exp_ne_sq_iff [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] (g : GluingData) (hL : 10 < g.depth) {w : ℂ} (hw : ‖w‖ < 1) :
    (2 * localCoordAtOne (exp w) ≠ (g.expNegDepth : ℂ) ^ 2 ∧ 2 * localCoordAtOne (exp w) ≠ -(g.expNegDepth : ℂ) ^ 2) ↔
    (w ≠ puncturePos g.depth ∧ w ≠ -puncturePos g.depth) := by
  have X := ((Fact.out : PunctureEstimatesHold) g.depth hL).localCoordAtOne_exp_puncturePos
  have A := (Fact.out : TwoArtanhHalfProperties).twoArtanhHalf_localCoord_exp
  have ps := norm_puncturePos_le hL
  have inj : ∀ a b : ℂ, ‖a‖ < 3 → ‖b‖ < 3 → localCoordAtOne (exp a) = localCoordAtOne (exp b) → a = b := by
    intro a b ha hb hab; rw [← (A a ha).1, ← (A b hb).1, hab]
  rw [expNegDepth_sq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => h1 ?_, fun e => h2 ?_⟩
    · rw [e, X.1]
    · rw [e, X.2]; ring
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => h1 (inj _ _ (by linarith) (by linarith) ?_), fun e => h2 (inj _ _ (by linarith) (by linarith) ?_)⟩
    · rw [X.1]; linear_combination e / 2
    · rw [X.2]; linear_combination e / 2

theorem bound_of_half_le_norm_of_norm_lt_one [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] {L : ℝ} (hL : 10 < L) {w : ℂ} (hw : ‖w‖ < 1) (hw2 : 1 / 2 ≤ ‖w‖) :
    |logNorm (twistCoordOfLog L w)| ≤ 2 ∧ w ≠ puncturePos L ∧ w ≠ -puncturePos L := by
  have ps := norm_puncturePos_le hL
  have e := exp_neg_two_mul_le_of_lt hL
  have sz := ((Fact.out : TwoArtanhHalfProperties).norm_localCoord_exp_bounds w hw.le).1
  refine ⟨((Fact.out : PunctureEstimatesHold) L hL).abs_logNorm_le_two_of_between w (by linarith) (Or.inr (by linarith)), fun h => ?_, fun h => ?_⟩
  · rw [h] at hw2; linarith [ps.1]
  · rw [h] at hw2; linarith [ps.2]

theorem abs_div_lt_iff_two_mul_abs_lt {L : ℝ} (hL : 0 < L) (x : ℝ) : |x / (L / 1000)| < 250 ↔ 2 * |x| < L / 2 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < L / 1000), div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem abs_div_le_iff_two_mul_abs_le {L : ℝ} (hL : 0 < L) (x : ℝ) : |x / (L / 1000)| ≤ 240 ↔ 2 * |x| ≤ 12 / 25 * L := by
  rw [abs_div, abs_of_pos (by positivity : 0 < L / 1000), div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end MonopoleEquations.NeckGluingCoordinates
