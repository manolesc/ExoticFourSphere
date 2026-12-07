import MonopoleEquations.CuspNeckDensities.DensityLatticePeriodicity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma abs_sub_mul_round_div_le_abs {Q : ℝ} (hQ : 0 < Q) (y : ℝ) : |y - Q * round (y / Q)| ≤ |y| ∧
    |y - Q * round (y / Q)| ≤ Q / 2 := by
  have e : y - Q * round (y / Q) = Q * (y / Q - round (y / Q)) := by field_simp
  rw [e, abs_mul, abs_of_pos hQ]
  constructor
  · have := round_le (y / Q) 0
    simp only [Int.cast_zero, sub_zero] at this
    calc Q * |y / Q - round (y / Q)| ≤ Q * |y / Q| := mul_le_mul_of_nonneg_left this hQ.le
      _ = |y| := by rw [abs_div, abs_of_pos hQ]; field_simp
  · have := abs_sub_round (y / Q)
    nlinarith

lemma neg_two_mul_log_le_periodicCosecantProfile {sm : ℝ → ℝ} (hsm : IsSmoothAbs sm) {s Q : ℝ} (hs : 1 ≤ s) (hQ : 0 < Q) (y : ℝ) :
    -2 * Real.log (|y| + 1 + s) ≤ periodicCosecantProfile sm s Q y := by
  unfold periodicCosecantProfile twoLogCosecantProfile
  have hr := (abs_sub_mul_round_div_le_abs hQ y).1
  set r := y - Q * round (y / Q)
  have ha1 : 1 ≤ sm r + s := by have := (hsm.abs_bounds_and_deriv_bounds r).1; have := abs_nonneg r; linarith
  have ha2 : sm r + s ≤ |y| + 1 + s := by have := (hsm.abs_bounds_and_deriv_bounds r).2.1; linarith
  have hlog : Real.log (Real.sinc (π * (Q + 2 * s)⁻¹ * (sm r + s))) ≤ 0 := by
    rw [← Real.log_abs]; exact Real.log_nonpos (abs_nonneg _) (Real.abs_sinc_le_one _)
  have := Real.log_le_log (by linarith) ha2
  linarith

lemma periodicCosecantProfile_le_log_nine (hl : TwoLogCosecantProfileProperties) {sm : ℝ → ℝ} (hsm : IsSmoothAbs sm) {s Q : ℝ} (hs : 1 ≤ s) (hQ : 4 < Q) (y : ℝ) :
    periodicCosecantProfile sm s Q y ≤ Real.log 9 := by
  unfold periodicCosecantProfile
  have hr := (abs_sub_mul_round_div_le_abs (by linarith) y).2
  set r := y - Q * round (y / Q)
  have ha1 : 1 ≤ sm r + s := by have := (hsm.abs_bounds_and_deriv_bounds r).1; have := abs_nonneg r; linarith
  have ha2 : sm r + s ≤ Q / 2 + 1 + s := by have := (hsm.abs_bounds_and_deriv_bounds r).2.1; linarith
  have hτ : 0 ≤ (Q + 2 * s)⁻¹ := by positivity
  have hτa : (Q + 2 * s)⁻¹ * (sm r + s) ≤ 2 / 3 := by
    rw [inv_mul_le_iff₀ (by linarith)]; linarith
  have hb := hl.exp_le_nine_div_sq _ _ hτ (by linarith) hτa
  have h9 : 9 / (sm r + s) ^ 2 ≤ 9 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have := Real.log_le_log (Real.exp_pos _) (hb.trans h9)
  rwa [Real.log_exp] at this

lemma log_quarter_baseModulus_add_nonneg (h : DensityHypotheses P) : 0 ≤ Real.log (P.baseModulus / 4 + 2 + P.sliceParam) := by
  have := h.isAdmissible.one_le_neckShift; have := le_baseModulus h
  exact Real.log_nonneg (by linarith)

end MonopoleEquations.CuspDensityBounds
