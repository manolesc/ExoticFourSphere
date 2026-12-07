import MonopoleEquations.AreaEstimates.DepthParameterBounds
open scoped ContDiff Topology Real
open Set Filter Complex
noncomputable section
namespace MonopoleEquations.GluingParameterBounds
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions

theorem periodLatticePoint_of_six_le (P : LengthIndependentData) (h : P.StandardHypotheses) (τ B : ℝ) (hτ : 6 ≤ τ) (j k : ℤ) :
    P.periodLatticePoint τ B j k = (((2 * j + k : ℝ)) * (P.baseModulus / 2 + B) : ℝ) +
      ((k * (2 * π) - (2 * j + k : ℝ) * (4 * π / 3)) : ℝ) * I := by
  have g1 : P.rampedModulus τ = P.baseModulus := (h.coordinateFamilySpec.contDiff_rampedModulus.2 τ).2.1 (by linarith)
  have e2 : smoothStep (τ - 2) = 1 := smoothStep_eq_one_of_one_le (by linarith)
  have e4 : smoothStep (τ - 4) = 1 := smoothStep_eq_one_of_one_le (by linarith)
  have e5 : smoothStep (τ - 5) = 1 := smoothStep_eq_one_of_one_le (by linarith)
  simp only [LengthIndependentData.periodLatticePoint, LengthIndependentData.rotationAngle, g1, e2, e4, e5]
  push_cast; ring

theorem re_periodLatticePoint_of_six_le (P : LengthIndependentData) (h : P.StandardHypotheses) (τ B : ℝ) (hτ : 6 ≤ τ) (j k : ℤ) :
    (P.periodLatticePoint τ B j k).re = (2 * j + k : ℝ) * (P.baseModulus / 2 + B) := by
  rw [periodLatticePoint_of_six_le P h τ B hτ j k]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem exists_lengthFamily_bounds (P : LengthIndependentData) (hstd : P.StandardHypotheses) : ∃ C₀ L₀ : ℝ, ∀ C, C₀ ≤ C → ∀ g : GluingData, P.GluingHypotheses g → L₀ ≤ g.depth →
    DeformationTimeMarginBounds P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C ∧ PeriodScaleBounds P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C ∧
      PeriodScaleAntitone P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  have hok := hstd.isAdmissible
  have hl := two_thousand_le_baseModulus P hok
  have hA := two_hundred_pi_le_collarLength P hok
  have hp : 3 < π := Real.pi_gt_three
  have hss := hok.one_le_neckShift
  refine ⟨9 + P.collarMargin + |P.massConst| + P.collarLength P.baseBound, 0, ?_⟩
  intro C hC g hg _
  have hpar := pathParameterBounds_of_standardHypotheses P g.depth hstd hg.le_depth
  have hL : 1000 * P.baseModulus ≤ g.depth := by nlinarith [hg.le_depth]
  have ha := one_le_log_div_baseModulus P hok hg.le_depth
  have hmg : 1 ≤ P.collarMargin := by simp only [LengthIndependentData.collarMargin, LengthIndependentData.bumpRadius]; linarith
  have hMc := abs_nonneg P.massConst
  have hLp : 0 < g.depth := by linarith
  have hlogL : 1 ≤ Real.log g.depth := by
    rw [Real.le_log_iff_exp_le hLp]
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hlogl : 0 ≤ Real.log P.baseModulus := Real.log_nonneg (by linarith)
  have hd : P.totalDepth g.depth = 8 + Real.log g.depth - Real.log P.baseModulus := by
    simp only [LengthIndependentData.totalDepth, LengthIndependentData.logDepth]; rw [Real.log_div hLp.ne' (by linarith)]; ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · show 1 ≤ P.totalDepth g.depth
    simp only [LengthIndependentData.totalDepth, LengthIndependentData.logDepth]; linarith
  · show P.totalDepth g.depth ≤ C * Real.log g.depth
    rw [hd]; nlinarith [mul_le_mul_of_nonneg_right (show (9 : ℝ) ≤ C by linarith) (by linarith : (0 : ℝ) ≤ Real.log g.depth)]
  · exact hmg
  · show P.collarMargin ≤ C
    linarith
  · intro σ hσ
    change P.totalDepth g.depth ≤ σ at hσ
    have h6 : 6 ≤ P.shiftedDepth g.depth σ := ((hpar.rampTime_spec σ).2.2.1).1 hσ
    obtain ⟨hAB1, hAB2, -⟩ := hpar.collarLength_spec σ
    have hpos : 0 < P.interpolatedCollarLength g.depth σ := by linarith
    show 0 < 2 * π / P.interpolatedCollarLength g.depth σ ∧ 2 * π / P.interpolatedCollarLength g.depth σ ≤ 1 / 100 ∧ |P.massConst| ≤ C ∧
      P.periodLatticePoint (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ) (-1) 2 = 4 * π * I ∧
      2 * π / (2 * π / P.interpolatedCollarLength g.depth σ) - P.collarMargin ≤ |(P.periodLatticePoint (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ) 0 1).re| ∧
      ∀ j k : ℤ, (P.periodLatticePoint (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ) j k).re =
        (2 * j + k) * (P.periodLatticePoint (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ) 0 1).re
    refine ⟨div_pos (by positivity) hpos, ?_, by linarith, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ hpos]; linarith
    · rw [periodLatticePoint_of_six_le P hstd _ _ h6]; push_cast; ring
    · rw [re_periodLatticePoint_of_six_le P hstd _ _ h6]
      have e : 2 * π / (2 * π / P.interpolatedCollarLength g.depth σ) = P.interpolatedCollarLength g.depth σ := by field_simp
      rw [e, ← hAB1]
      have hB := (hpar.collarLength_spec σ).2.2.1.1
      have hR : 0 < P.bumpRadius := by simp only [LengthIndependentData.bumpRadius]; linarith
      have hB0 := hok.ten_mul_radius_le_stretchThreshold
      have : (0 : ℝ) ≤ P.baseModulus / 2 + P.interpolatedBound g.depth σ := by linarith
      push_cast
      rw [show (2 * (0 : ℝ) + 1) * (P.baseModulus / 2 + P.interpolatedBound g.depth σ) = P.baseModulus / 2 + P.interpolatedBound g.depth σ by ring, abs_of_nonneg this]
      simp only [LengthIndependentData.collarLength, LengthIndependentData.halfBaseModulus, LengthIndependentData.collarMargin, LengthIndependentData.bumpRadius]; linarith
    · intro j k
      rw [re_periodLatticePoint_of_six_le P hstd _ _ h6, re_periodLatticePoint_of_six_le P hstd _ _ h6]; push_cast; ring
  · show AntitoneOn (fun s => 2 * π / P.interpolatedCollarLength g.depth s) (Ici (P.totalDepth g.depth))
    intro a _ b _ hab
    have ha' : 0 < P.interpolatedCollarLength g.depth a := by linarith [(hpar.collarLength_spec a).2.1]
    exact div_le_div_of_nonneg_left (by positivity) ha' (hpar.monotone.1 hab)
  · show C⁻¹ ≤ 2 * π / P.interpolatedCollarLength g.depth (P.totalDepth g.depth)
    have e : P.interpolatedCollarLength g.depth (P.totalDepth g.depth) = P.collarLength P.baseBound := by
      simp only [LengthIndependentData.interpolatedCollarLength]; rw [sub_self, smoothStep_eq_zero_of_nonpos le_rfl]; ring
    rw [e]
    have hABp : 0 < P.collarLength P.baseBound := by linarith
    have h1 : C⁻¹ ≤ (P.collarLength P.baseBound)⁻¹ := inv_anti₀ hABp (by linarith)
    have h2 : (P.collarLength P.baseBound)⁻¹ ≤ 2 * π / P.collarLength P.baseBound := by
      rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (inv_nonneg.2 hABp.le) (by linarith)
    linarith
  · show 2 * π / P.interpolatedCollarLength g.depth (P.totalDepth g.depth + 1) = (g.depth ^ 3)⁻¹
    rw [(hpar.collarLength_spec (P.totalDepth g.depth + 1)).2.2.2.2 le_rfl]
    field_simp

end MonopoleEquations.GluingParameterBounds

namespace MonopoleEquations.SurfaceDegenerationHypotheses
theorem numericalBounds : NumericalBounds := fun P h _ => MonopoleEquations.GluingParameterBounds.exists_lengthFamily_bounds P h
instance instFactNumericalBounds : Fact NumericalBounds := ⟨numericalBounds⟩
end MonopoleEquations.SurfaceDegenerationHypotheses
