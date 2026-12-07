import MonopoleEquations.CuspNeckDensities.ThickPuncturedDiscChartData
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.ThickPuncturedDiscCharts
noncomputable section
namespace MonopoleEquations.CompactParamSets

lemma isCompact_compactCentreSet (P : LengthIndependentData) (b : ℝ) : IsCompact (compactCentreSet P b) := by
  have hc : IsClosed (compactCentreSet P b) := by
    simp only [compactCentreSet, ofPred_and]
    refine (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter (isClosed_le ?_ ?_))
    · exact continuous_const.mul (continuous_id.add continuous_const).norm
    · exact continuous_const.mul (continuous_id.sub continuous_const).norm
  refine (isCompact_closedBall (0 : ℂ) (Real.exp (logRadiusBound P b))).of_isClosed_subset hc ?_
  intro y hy
  simpa [mem_closedBall, dist_zero_right] using hy.2.1

lemma isCompact_compactParamSet (P : LengthIndependentData) (b : ℝ) : IsCompact (compactParamSet P b) := by
  have hc : IsClosed (compactParamSet P b) := by
    unfold compactParamSet
    refine (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (continuous_fst.mul continuous_const) continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))))
  refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (scaleOfModulus P.constants P.baseModulus, scaleOfModulus P.constants P.baseModulus))).of_isClosed_subset hc ?_
  intro p hp
  obtain ⟨h1, h2, -, h4, h5⟩ := hp
  exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩

lemma isOpen_openParamNhd (P : LengthIndependentData) (b : ℝ) : IsOpen (openParamNhd P b) := by
  unfold openParamNhd
  refine (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((isOpen_lt ((continuous_abs.comp continuous_fst).mul continuous_const) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))

lemma isOpen_openCentreNhd (P : LengthIndependentData) (b : ℝ) : IsOpen (openCentreNhd P b) := by
  simp only [openCentreNhd, ofPred_and]
  refine (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt ?_ ?_))
  · exact continuous_const.mul (continuous_id.add continuous_const).norm
  · exact continuous_const.mul (continuous_id.sub continuous_const).norm

lemma compactCentreSet_subset_openCentreNhd (P : LengthIndependentData) (b : ℝ) : compactCentreSet P b ⊆ openCentreNhd P b := by
  intro y ⟨h1, h2, h3⟩
  refine ⟨lt_of_lt_of_le (Real.exp_lt_exp.2 (by linarith)) h1,
    lt_of_le_of_lt h2 (Real.exp_lt_exp.2 (by linarith)), ?_⟩
  have hy1 : y ≠ 1 := by
    rintro rfl
    have : (0 : ℝ) < Real.exp (-P.thickRadius) * ‖(1 : ℂ) + 1‖ := by
      apply mul_pos (Real.exp_pos _); norm_num
    simp at h3; linarith
  have hpos : 0 < ‖y - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hy1)
  rcases (norm_nonneg (y + 1)).eq_or_lt with h0 | h0
  · rw [← h0]; simpa using hpos
  · have : Real.exp (-(P.thickRadius + 1)) * ‖y + 1‖ < Real.exp (-P.thickRadius) * ‖y + 1‖ :=
      mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) h0
    linarith

lemma compactParamSet_subset_openParamNhd (P : LengthIndependentData) (b : ℝ) (htl : 0 < scaleOfModulus P.constants P.baseModulus) : compactParamSet P b ⊆ openParamNhd P b := by
  intro p ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg h1]; linarith
  · rw [abs_of_nonneg h1]; linarith
  · rw [abs_of_nonneg h4]; linarith

end MonopoleEquations.CompactParamSets

namespace MonopoleEquations.ConjugateBasePotentialPositivity
open MonopoleEquations.CompactParamSets

theorem isCompact_compactDomain_subset_openDomain (P : LengthIndependentData) (b : ℝ) (hok : P.IsAdmissible) : IsCompact (compactDomain P b) ∧ IsOpen (openDomain P b) ∧ compactDomain P b ⊆ openDomain P b ∧
    compactCentreSet P b ⊆ openCentreNhd P b := by
  have hA1 := hok.one_le_lengthOffset
  have hl0 : 0 < P.baseModulus := by have := hok.hundred_mul_terminalDepth_add_lengthOffset_le; have := hok.initialDepth_add_two_le_terminalDepth; have := hok.twenty_le_initialDepth; nlinarith
  have htl : 0 < scaleOfModulus P.constants P.baseModulus := by unfold scaleOfModulus; apply inv_pos.2; linarith
  refine ⟨(isCompact_compactParamSet P b).prod (isCompact_compactCentreSet P b), (isOpen_openParamNhd P b).prod (isOpen_openCentreNhd P b),
    prod_mono (compactParamSet_subset_openParamNhd P b htl) (compactCentreSet_subset_openCentreNhd P b), compactCentreSet_subset_openCentreNhd P b⟩

end MonopoleEquations.ConjugateBasePotentialPositivity
