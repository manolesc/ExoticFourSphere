import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
import FourManifoldQuotient.TubeShearCutoffs.InterpolatedNorm
open scoped ContDiff Topology ComplexConjugate
open Set Complex FourManifoldQuotient FourManifoldQuotient.CutoffNearOne
noncomputable section
namespace MonopoleEquations.CutoffProfile
open MonopoleEquations.BubbleGluing

def cutoffVanishingAtInfinity (w : ℂ) : ℝ := 1 - smoothCutoff (1 / (cutoffRadius ^ 2 * ‖w‖ ^ 2))
def cutoffVanishingAtZero (w : ℂ) : ℝ := 1 - smoothCutoff (‖w‖ ^ 2 / cutoffRadius ^ 2)
def cutoffSupportedNearOne (w : ℂ) : ℝ := smoothCutoff (‖w - 1‖ ^ 2 / cutoffRadius ^ 2)
def normalizationNumerator (w : ℂ) : ℂ := (cutoffVanishingAtInfinity w : ℂ) - (cutoffVanishingAtZero w : ℂ) * w
def normalizationDenominator (w : ℂ) : ℂ := 1 - (cutoffSupportedNearOne w : ℂ) * (1 - w) / 2

lemma cutoffOneSub_eq_div (w : ℂ) : cutoffOneSubAtThreePoints w = normalizationNumerator w / normalizationDenominator w := by
  simp only [cutoffOneSubAtThreePoints, normalizationNumerator, normalizationDenominator, cutoffVanishingAtInfinity, cutoffVanishingAtZero, cutoffSupportedNearOne, Complex.normSq_eq_norm_sq]

lemma cutoffVanishingAtInfinity_mem_Icc (w : ℂ) : 0 ≤ cutoffVanishingAtInfinity w ∧ cutoffVanishingAtInfinity w ≤ 1 := by
  have := smoothCutoff_mem_Icc (1 / (cutoffRadius ^ 2 * ‖w‖ ^ 2)); unfold cutoffVanishingAtInfinity; constructor <;> linarith
lemma cutoffVanishingAtZero_mem_Icc (w : ℂ) : 0 ≤ cutoffVanishingAtZero w ∧ cutoffVanishingAtZero w ≤ 1 := by
  have := smoothCutoff_mem_Icc (‖w‖ ^ 2 / cutoffRadius ^ 2); unfold cutoffVanishingAtZero; constructor <;> linarith
lemma cutoffSupportedNearOne_mem_Icc (w : ℂ) : 0 ≤ cutoffSupportedNearOne w ∧ cutoffSupportedNearOne w ≤ 1 := smoothCutoff_mem_Icc _

lemma cutoffVanishingAtInfinity_eq_one_of_norm_le (w : ℂ) (hw : w ≠ 0) (h : ‖w‖ ≤ 50) : cutoffVanishingAtInfinity w = 1 := by
  have hp : 0 < ‖w‖ := norm_pos_iff.2 hw
  unfold cutoffVanishingAtInfinity; rw [smoothCutoff_eq_zero_of_two_le]; · ring
  rw [le_div_iff₀ (by unfold cutoffRadius; positivity)]; unfold cutoffRadius; nlinarith
lemma cutoffVanishingAtInfinity_eq_zero_of_le_norm (w : ℂ) (h : 100 ≤ ‖w‖) : cutoffVanishingAtInfinity w = 0 := by
  unfold cutoffVanishingAtInfinity; rw [smoothCutoff_eq_one_of_le_one]; · ring
  rw [div_le_one (by unfold cutoffRadius; positivity)]; unfold cutoffRadius; nlinarith
lemma cutoffVanishingAtZero_eq_zero_of_norm_le (w : ℂ) (h : ‖w‖ ≤ 1 / 100) : cutoffVanishingAtZero w = 0 := by
  have := norm_nonneg w
  unfold cutoffVanishingAtZero; rw [smoothCutoff_eq_one_of_le_one]; · ring
  rw [div_le_one (by unfold cutoffRadius; positivity)]; unfold cutoffRadius; nlinarith
lemma cutoffVanishingAtZero_eq_one_of_le_norm (w : ℂ) (h : 1 / 50 ≤ ‖w‖) : cutoffVanishingAtZero w = 1 := by
  unfold cutoffVanishingAtZero; rw [smoothCutoff_eq_zero_of_two_le]; · ring
  rw [le_div_iff₀ (by unfold cutoffRadius; positivity)]; unfold cutoffRadius; nlinarith
lemma cutoffSupportedNearOne_eq_one_of_norm_sub_le (w : ℂ) (h : ‖w - 1‖ ≤ 1 / 100) : cutoffSupportedNearOne w = 1 := by
  have := norm_nonneg (w - 1)
  unfold cutoffSupportedNearOne; rw [smoothCutoff_eq_one_of_le_one]
  rw [div_le_one (by unfold cutoffRadius; positivity)]; unfold cutoffRadius; nlinarith
lemma cutoffSupportedNearOne_eq_zero_of_le_norm_sub (w : ℂ) (h : 1 / 50 ≤ ‖w - 1‖) : cutoffSupportedNearOne w = 0 := by
  unfold cutoffSupportedNearOne; rw [smoothCutoff_eq_zero_of_two_le]
  rw [le_div_iff₀ (by unfold cutoffRadius; positivity)]; unfold cutoffRadius; nlinarith

lemma one_sub_norm_le_norm_sub_one (w : ℂ) : 1 - ‖w‖ ≤ ‖w - 1‖ := by
  have := norm_sub_norm_le (1 : ℂ) w; rw [norm_sub_rev] at this; simpa using this
lemma norm_sub_one_le_norm_sub_one (w : ℂ) : ‖w‖ - 1 ≤ ‖w - 1‖ := by
  have := norm_sub_norm_le w (1 : ℂ); simpa using this
lemma norm_sub_one_le_norm_add_one (w : ℂ) : ‖w - 1‖ ≤ ‖w‖ + 1 := by
  have := norm_sub_le w (1 : ℂ); simpa using this

lemma norm_normalizationDenominator_sub_one_le (w : ℂ) : ‖normalizationDenominator w - 1‖ ≤ 1 / 100 := by
  rcases le_or_gt (1 / 50) ‖w - 1‖ with h | h
  · simp [normalizationDenominator, cutoffSupportedNearOne_eq_zero_of_le_norm_sub w h]
  · have hc := cutoffSupportedNearOne_mem_Icc w
    have e : normalizationDenominator w - 1 = -((cutoffSupportedNearOne w : ℂ) * (1 - w) / 2) := by unfold normalizationDenominator; ring
    rw [e, norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.1,
      norm_sub_rev]
    have : cutoffSupportedNearOne w * ‖w - 1‖ ≤ ‖w - 1‖ := by nlinarith [norm_nonneg (w - 1)]
    simp only [Complex.norm_ofNat]; linarith

lemma norm_normalizationDenominator_mem_Icc (w : ℂ) : 99 / 100 ≤ ‖normalizationDenominator w‖ ∧ ‖normalizationDenominator w‖ ≤ 101 / 100 := by
  have h := norm_normalizationDenominator_sub_one_le w
  have a := norm_sub_norm_le (normalizationDenominator w) 1
  have b := norm_sub_norm_le 1 (normalizationDenominator w)
  rw [norm_sub_rev] at b
  simp only [norm_one] at a b
  constructor <;> linarith

lemma normalizationDenominator_ne_zero (w : ℂ) : normalizationDenominator w ≠ 0 := by
  intro h; have := (norm_normalizationDenominator_mem_Icc w).1; rw [h, norm_zero] at this; linarith

end MonopoleEquations.CutoffProfile
