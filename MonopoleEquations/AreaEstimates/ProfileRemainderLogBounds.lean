import MonopoleEquations.AreaEstimates.LogSincProfileBounds
open scoped ContDiff Topology Real ComplexConjugate ENNReal
open Set Metric Filter MeasureTheory Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndCoordinateAreaEstimates
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

def profileRemainder (c : ConstantChoice) (D : TubeFace) (w : ℂ) : ℝ := pantsLogDensity w + ∑ j, -(smoothStep (c.neighbourDepth D j w - c.terminalDepth) * pantsEndLogDensity D j w)

lemma basePotential_eq_profileRemainder_add_sum (c : ConstantChoice) (t : ℝ) (D : TubeFace) (w : ℂ) : c.basePotential t D w = profileRemainder c D w +
    ∑ j, (selfInteractionTerm c.lengthOffset t (c.neighbourDepth D j w) + if cornerInTriangle D j then 0 else farInteractionTerm c.lengthOffset t (c.neighbourDepth D j w)) := by
  simp only [ConstantChoice.basePotential, profileRemainder, Finset.sum_add_distrib]; ring

lemma norm_le_exp_and_exp_neg_le_norm {w : ℂ} {R : ℝ} (hw : w ≠ 0) (hR : |logNorm w| ≤ R) :
    ‖w‖ ≤ Real.exp R ∧ Real.exp (-R) ≤ ‖w‖ := by
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  unfold logNorm at hR
  obtain ⟨h1, h2⟩ := abs_le.mp hR
  constructor
  · calc ‖w‖ = Real.exp (Real.log ‖w‖) := (Real.exp_log hp).symm
      _ ≤ Real.exp R := Real.exp_le_exp.mpr h2
  · calc Real.exp (-R) ≤ Real.exp (Real.log ‖w‖) := Real.exp_le_exp.mpr h1
      _ = ‖w‖ := Real.exp_log hp

lemma log_le_sub_one_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx

lemma abs_log_norm_sub_one_le {w : ℂ} {R δ : ℝ} (hw : w ≠ 0) (hR : |logNorm w| ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h1 : δ ≤ ‖w - 1‖) : |Real.log ‖w - 1‖| ≤ Real.exp R - Real.log δ := by
  have hE := (norm_le_exp_and_exp_neg_le_norm hw hR).1
  have hp : 0 < ‖w - 1‖ := lt_of_lt_of_le hδ h1
  have hle : ‖w - 1‖ ≤ Real.exp R + 1 := by
    have := norm_sub_le w 1; simp at this; linarith
  have a1 : Real.log ‖w - 1‖ ≤ Real.exp R := by
    have := log_le_sub_one_of_pos hp; linarith
  have a2 : Real.log δ ≤ Real.log ‖w - 1‖ := Real.log_le_log hδ h1
  have a3 : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
  have a4 : 0 < Real.exp R := Real.exp_pos R
  rw [abs_le]; constructor <;> linarith

lemma abs_log_norm_add_one_le {w : ℂ} {R : ℝ} (hw : w ≠ 0) (hR : |logNorm w| ≤ R) (h1 : 1 ≤ ‖w + 1‖) :
    |Real.log ‖w + 1‖| ≤ Real.exp R := by
  have hE := (norm_le_exp_and_exp_neg_le_norm hw hR).1
  have hle : ‖w + 1‖ ≤ Real.exp R + 1 := by
    have := norm_add_le w 1; simp at this; linarith
  have a1 : Real.log ‖w + 1‖ ≤ Real.exp R := by
    have := log_le_sub_one_of_pos (by linarith : 0 < ‖w + 1‖); linarith
  have a2 : 0 ≤ Real.log ‖w + 1‖ := Real.log_nonneg h1
  rw [abs_le]; constructor <;> linarith

def expBoundConstant (R δ : ℝ) : ℝ := (1 + Real.exp R ^ 2 + (Real.exp R + 1) ^ 2) / 2 + 1 + 2 * R + 2 * (Real.exp R - Real.log δ)

lemma abs_pantsLogDensity_le {w : ℂ} {R δ : ℝ} (hw : w ≠ 0) (hR : |logNorm w| ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h1 : δ ≤ ‖w - 1‖) : |pantsLogDensity w| ≤ expBoundConstant R δ := by
  have hE := (norm_le_exp_and_exp_neg_le_norm hw hR).1
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hp1 : 0 < ‖w - 1‖ := lt_of_lt_of_le hδ h1
  have hle : ‖w - 1‖ ≤ Real.exp R + 1 := by
    have := norm_sub_le w 1; simp at this; linarith
  have hw1 := abs_log_norm_sub_one_le hw hR hδ hδ1 h1
  have hlg : logNorm (w * (w - 1)) = Real.log ‖w‖ + Real.log ‖w - 1‖ := by
    unfold logNorm; rw [norm_mul, Real.log_mul hp.ne' hp1.ne']
  set a := (1 + ‖w‖ ^ 2 + ‖w - 1‖ ^ 2) / 2 with ha
  have ha1 : 1 / 2 ≤ a := by rw [ha]; nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖w - 1‖]
  have ha2 : a ≤ (1 + Real.exp R ^ 2 + (Real.exp R + 1) ^ 2) / 2 := by
    rw [ha]
    have : ‖w‖ ^ 2 ≤ Real.exp R ^ 2 := pow_le_pow_left₀ hp.le hE 2
    have : ‖w - 1‖ ^ 2 ≤ (Real.exp R + 1) ^ 2 := pow_le_pow_left₀ hp1.le hle 2
    linarith
  have l1 : Real.log a ≤ a - 1 := log_le_sub_one_of_pos (by linarith)
  have l2 : Real.log (1 / 2) ≤ Real.log a := Real.log_le_log (by norm_num) ha1
  have l3 : Real.log (1 / 2) = -Real.log 2 := by simp [Real.log_inv]
  have l4 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hR' := hR; unfold logNorm at hR'
  have hw1' := abs_le.mp hw1
  have hR'' := abs_le.mp hR'
  unfold pantsLogDensity expBoundConstant
  rw [hlg, ← ha, abs_le]
  constructor <;> nlinarith [Real.exp_pos R]

end MonopoleEquations.EndCoordinateAreaEstimates
