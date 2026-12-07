import MonopoleEquations.ExponentialDecay.CutoffCrossTermBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LogarithmicCutoffEstimates
open PlanarFieldEquations

theorem twiceUnitDiscVolume_nonneg : 0 ≤ twiceUnitDiscVolume := by unfold twiceUnitDiscVolume; positivity

theorem mul_exp_neg_add_inv_sq_le_div {L : ℝ} (hL : 1 ≤ L) :
    L * (Real.exp (-L / 3) + Real.exp (-L) + 1 / L ^ 2) ≤ 21 / L := by
  have hL0 : 0 < L := by linarith
  have q1 := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ L / 3)
  have q2 := Real.quadratic_le_exp_of_nonneg hL0.le
  have a1 : Real.exp (-L / 3) ≤ 18 / L ^ 2 := by
    rw [show -L / 3 = -(L / 3) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity),
      inv_div]
    nlinarith [sq_nonneg L]
  have a2 : Real.exp (-L) ≤ 2 / L ^ 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    nlinarith [sq_nonneg L]
  have : L * (18 / L ^ 2 + 2 / L ^ 2 + 1 / L ^ 2) = 21 / L := by field_simp; ring
  calc L * (Real.exp (-L / 3) + Real.exp (-L) + 1 / L ^ 2)
      ≤ L * (18 / L ^ 2 + 2 / L ^ 2 + 1 / L ^ 2) := by gcongr
    _ = 21 / L := this

theorem exists_abs_integral_logRadialCutoff_mul_le_div [Fact DbarIntegralIdentities] [Fact PointwiseSumOfSquaresIdentity] [Fact SpinorNormSqWeightedDivGradFormula] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] {t₀ t' τ C R : ℝ}
    {c : ℂ → FieldSpace} (h : SeedAsymptoticSolution t₀ t' τ c R C) :
    ∃ A, 0 ≤ A ∧ ∀ L, 1 ≤ L → |∫ z, logRadialCutoff L z * relativeCurrentDiv t₀ t' τ c z| ≤ A / L := by
  obtain ⟨A, hA, hM⟩ := exists_abs_cutoffCrossTerm_le_annulusInvSqIndicator h
  refine ⟨twiceUnitDiscVolume * A * 21, by have := twiceUnitDiscVolume_nonneg; positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  obtain ⟨-, hAi, e1⟩ := integral_logRadialCutoff_mul_relativeCurrentDiv h hL0
  obtain ⟨hWg, hUD, e2⟩ := integral_fiberWarpProduct_mul_grad_spinorNormSq h hL0
  set K := A * (Real.exp (-L / 3) + Real.exp (-L) + 1 / L ^ 2)
  obtain ⟨hMi, hMe⟩ := integral_annulusInvSqIndicator hL0 K
  have hae : (fun z => cutoffCrossTerm t₀ t' τ c L z + spinorNormSq c z * warpProductCutoffTerm τ L z) =ᵐ[volume]
      (fun z => (logCutoffGradRe L z * relativeCurrentRe t₀ t' τ c z + logCutoffGradIm L z * warpedCurrentIm t₀ t' τ c z) +
      (warpedMetric τ).fiberWarpProduct z * (logCutoffGradRe L z * derivAlongReal (spinorNormSq c) z + logCutoffGradIm L z * derivAlongImag (spinorNormSq c) z) + spinorNormSq c z * warpProductCutoffTerm τ L z) := by
    filter_upwards [ae_mem_puncturedPlane] with z hz
    rw [logCutoffGrad_mul_current_eq_cutoffCrossTerm_sub h hL0 hz]; ring
  have hint : ∫ z, (cutoffCrossTerm t₀ t' τ c L z + spinorNormSq c z * warpProductCutoffTerm τ L z) =
      ∫ z, (logCutoffGradRe L z * relativeCurrentRe t₀ t' τ c z + logCutoffGradIm L z * warpedCurrentIm t₀ t' τ c z) := by
    rw [integral_congr_ae hae, integral_add (f := fun z => (logCutoffGradRe L z * relativeCurrentRe t₀ t' τ c z + logCutoffGradIm L z * warpedCurrentIm t₀ t' τ c z) +
      (warpedMetric τ).fiberWarpProduct z * (logCutoffGradRe L z * derivAlongReal (spinorNormSq c) z + logCutoffGradIm L z * derivAlongImag (spinorNormSq c) z)) (g := fun z => spinorNormSq c z * warpProductCutoffTerm τ L z)
      (hAi.add hWg) hUD, integral_add hAi hWg, e2]; ring
  have hle : ‖∫ z, (cutoffCrossTerm t₀ t' τ c L z + spinorNormSq c z * warpProductCutoffTerm τ L z)‖ ≤ ∫ z : ℂ, annulusInvSqIndicator L K ‖z‖ := by
    refine norm_integral_le_of_norm_le hMi ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    rw [Real.norm_eq_abs]; exact hM L hL z hz
  rw [e1, abs_neg, ← hint, ← Real.norm_eq_abs]
  refine hle.trans ?_
  rw [hMe]
  have hLb := mul_exp_neg_add_inv_sq_le_div hL
  have hcv := twiceUnitDiscVolume_nonneg
  calc twiceUnitDiscVolume * K * L = twiceUnitDiscVolume * A * (L * (Real.exp (-L / 3) + Real.exp (-L) + 1 / L ^ 2)) := by
        simp only [K]; ring
    _ ≤ twiceUnitDiscVolume * A * (21 / L) := by gcongr
    _ = twiceUnitDiscVolume * A * 21 / L := by ring

end LogarithmicCutoffEstimates
end MonopoleEquations
