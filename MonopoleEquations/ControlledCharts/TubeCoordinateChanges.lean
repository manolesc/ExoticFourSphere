import MonopoleEquations.ControlledCharts.ScaledLogNormCoordinateChange
open scoped Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.GluingDepthEstimates

def coordChangeNegBoth (L X Y : ℝ) : ℝ × ℝ := (-X + 2 * L / 3, -Y + 2 * L / 3)
def coordChangeShear (L X Y : ℝ) : ℝ × ℝ := (X - L / 3, 2 * X + Y - 4 * L / 3)
def coordChangeNegSnd (L X Y : ℝ) : ℝ × ℝ := (X - L / 3, -Y + 2 * L / 3)

lemma le_of_abs_coordChangeNegBoth_le {L : ℝ} (hL : 0 < L) : ∀ X Y, |(coordChangeNegBoth L X Y).1| ≤ 30 * (L / 1000) →
    |(coordChangeNegBoth L X Y).2| ≤ 30 * (L / 1000) → L / 4 ≤ Y ∧ L / 4 ≤ 2 * X - (if (2 : Fin 3) = 2 then Y else 0) := by
  intro X Y h1 h2
  rw [if_pos rfl]
  simp only [coordChangeNegBoth] at h1 h2
  have := abs_le.1 h1
  have := abs_le.1 h2
  constructor <;> linarith

lemma le_of_abs_coordChangeShear_le {L : ℝ} (hL : 0 < L) {j : Fin 3} (hj : j ≠ 2) : ∀ X Y, |(coordChangeShear L X Y).1| ≤ 30 * (L / 1000) →
    |(coordChangeShear L X Y).2| ≤ 30 * (L / 1000) → L / 4 ≤ Y ∧ L / 4 ≤ 2 * X - (if j = 2 then Y else 0) := by
  intro X Y h1 h2
  rw [if_neg hj]
  simp only [coordChangeShear] at h1 h2
  have := abs_le.1 h1
  have := abs_le.1 h2
  constructor <;> linarith

lemma le_of_abs_coordChangeNegSnd_le {L : ℝ} (hL : 0 < L) {j : Fin 3} (hj : j ≠ 2) : ∀ X Y, |(coordChangeNegSnd L X Y).1| ≤ 30 * (L / 1000) →
    |(coordChangeNegSnd L X Y).2| ≤ 30 * (L / 1000) → L / 4 ≤ Y ∧ L / 4 ≤ 2 * X - (if j = 2 then Y else 0) := by
  intro X Y h1 h2
  rw [if_neg hj]
  simp only [coordChangeNegSnd] at h1 h2
  have := abs_le.1 h1
  have := abs_le.1 h2
  constructor <;> linarith

lemma abs_coordChangeNegBoth_sub_le (L : ℝ) : ∀ X Y X' Y' e, |X - X'| ≤ e → |Y - Y'| ≤ e →
    |(coordChangeNegBoth L X Y).1 - (coordChangeNegBoth L X' Y').1| ≤ 3 * e ∧ |(coordChangeNegBoth L X Y).2 - (coordChangeNegBoth L X' Y').2| ≤ 3 * e := by
  intro X Y X' Y' e h1 h2
  simp only [coordChangeNegBoth]
  have := abs_le.1 h1
  have := abs_le.1 h2
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma abs_coordChangeShear_sub_le (L : ℝ) : ∀ X Y X' Y' e, |X - X'| ≤ e → |Y - Y'| ≤ e →
    |(coordChangeShear L X Y).1 - (coordChangeShear L X' Y').1| ≤ 3 * e ∧ |(coordChangeShear L X Y).2 - (coordChangeShear L X' Y').2| ≤ 3 * e := by
  intro X Y X' Y' e h1 h2
  simp only [coordChangeShear]
  have := abs_le.1 h1
  have := abs_le.1 h2
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma abs_coordChangeNegSnd_sub_le (L : ℝ) : ∀ X Y X' Y' e, |X - X'| ≤ e → |Y - Y'| ≤ e →
    |(coordChangeNegSnd L X Y).1 - (coordChangeNegSnd L X' Y').1| ≤ 3 * e ∧ |(coordChangeNegSnd L X Y).2 - (coordChangeNegSnd L X' Y').2| ≤ 3 * e := by
  intro X Y X' Y' e h1 h2
  simp only [coordChangeNegSnd]
  have := abs_le.1 h1
  have := abs_le.1 h2
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma endCoordinate_zero_of_isVertical {D : TubeFace} (hV : isVertical D = true) (w : ℂ) : endCoordinate D 0 w = transitionAtZero w := by simp [endCoordinate, hV]
lemma endCoordinate_one_of_isVertical {D : TubeFace} (hV : isVertical D = true) (w : ℂ) : endCoordinate D 1 w = transitionAtInfinity w := by simp [endCoordinate, hV]
lemma endCoordinate_two_of_isVertical {D : TubeFace} (hV : isVertical D = true) (w : ℂ) : endCoordinate D 2 w = localCoordAtOne w := by simp [endCoordinate, hV]

lemma localCoordAtOne_ne_zero {w : ℂ} (h1 : w ≠ 1) (h : ‖w - 1‖ < 1) : localCoordAtOne w ≠ 0 := by
  unfold localCoordAtOne
  have h2 : w + 1 ≠ 0 := by
    intro h0
    have e : w - 1 = -2 := by linear_combination h0
    rw [e, norm_neg] at h
    norm_num at h
  exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 h1)) h2

end MonopoleEquations.GluingDepthEstimates
