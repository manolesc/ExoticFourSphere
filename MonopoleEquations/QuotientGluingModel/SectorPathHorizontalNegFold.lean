import MonopoleEquations.QuotientGluingModel.SectorPathHorizontalNegPreimage
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorPaths
open MonopoleEquations.BubbleGluing

theorem conj_primitiveEighthRoot : conj primitiveEighthRoot = primitiveEighthRoot⁻¹ := by
  unfold primitiveEighthRoot; rw [← Complex.exp_conj, ← Complex.exp_neg]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

theorem primitiveEighthRoot_mul_self : primitiveEighthRoot * primitiveEighthRoot = I := by
  unfold primitiveEighthRoot; rw [← Complex.exp_add]
  rw [show ((π / 4 : ℝ) : ℂ) * I + ((π / 4 : ℝ) : ℂ) * I = (π : ℂ) / 2 * I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

def horizontalNegFoldImage (g : GluingData) : ComplexTwoSpace := (-primitiveEighthRoot⁻¹, -I * (((expMulHeightUnit g (1000 / 3 - 36))⁻¹ : ℝ) : ℂ))

theorem horizontalNegFoldingMap_sectorEndInHorizontalNegChart (g : GluingData) : horizontalNegFoldingMap (sectorEndInHorizontalNegChart g) = horizontalNegFoldImage g := by
  have hE : (expMulHeightUnit g (1000 / 3 - 36) : ℂ) ≠ 0 := by exact_mod_cast (expMulHeightUnit_pos _).ne'
  refine Prod.ext ?_ ?_
  · show (conj (-primitiveEighthRoot⁻¹))⁻¹ = -primitiveEighthRoot⁻¹
    rw [map_neg, map_inv₀, conj_primitiveEighthRoot, inv_inv, inv_neg]
  · show (conj (-I * (expMulHeightUnit g (1000 / 3 - 36) : ℂ)))⁻¹ = -I * (((expMulHeightUnit g (1000 / 3 - 36))⁻¹ : ℝ) : ℂ)
    rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    field_simp
    rw [Complex.I_sq]; ring

theorem norm_neg_I_mul_ofReal (r : ℝ) (hr : 0 < r) : ‖-I * (r : ℂ)‖ = r := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

theorem norm_neg_primitiveEighthRoot_inv : ‖-primitiveEighthRoot⁻¹‖ = 1 := by rw [norm_neg, norm_inv, norm_primitiveEighthRoot, inv_one]

theorem scaledLogNorm_neg_I_mul_ofReal {g : GluingData} (r : ℝ) (hr : 0 < r) : g.scaledLogNorm (-I * (r : ℂ)) = Real.log r / g.heightUnit := by
  unfold GluingData.scaledLogNorm logNorm; rw [norm_neg_I_mul_ofReal r hr]

theorem scaledLogNorm_eq_zero_of_norm_eq_one {g : GluingData} {z : ℂ} (h : ‖z‖ = 1) : g.scaledLogNorm z = 0 := by
  unfold GluingData.scaledLogNorm logNorm; rw [h]; simp

theorem eq_halfAddInv_of_transitionAtInfinity_eq {w : ℂ} {c : ℝ} (hc : 0 < c) (h : transitionAtInfinity w = (c : ℂ)) : w = (halfAddInv c : ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h1 : 2 * w - 1 ≠ 0 := by
    intro h0; unfold transitionAtInfinity at h; rw [h0, div_zero] at h; exact hc' h.symm
  unfold transitionAtInfinity at h; unfold halfAddInv
  rw [div_eq_iff h1] at h
  push_cast; field_simp; linear_combination -h

section
variable {g : GluingData} (hg : g.IsAdmissible) [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.ParameterBoundsHold]
include hg

theorem sectorEndInHorizontalNegChart_chart_mem_middlePieceAwayFromCorners : sectorEndInHorizontalNegChart g ∈ g.normalizedTubeDomain .horizontalNeg ∧ g.normalizedTubeChart .horizontalNeg (sectorEndInHorizontalNegChart g) ∈ g.middlePieceAwayFromCorners := by
  have hP : g.CutoffProfileProperties := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  have hE := expMulHeightUnit_pos (g := g) (1000 / 3 - 36)
  have hbig : 100 ≤ expMulHeightUnit g (1000 / 3 - 36) := le_expMulHeightUnit_of_le hP (by norm_num)
  have hl : g.scaledLogNorm (sectorEndInHorizontalNegChart g).2 = 1000 / 3 - 36 := by
    show g.scaledLogNorm (-I * (expMulHeightUnit g (1000 / 3 - 36) : ℂ)) = _
    rw [scaledLogNorm_neg_I_mul_ofReal _ hE, expMulHeightUnit, Real.log_exp]; have := hundred_le_heightUnit hP; field_simp
  have hn : ‖(sectorEndInHorizontalNegChart g).2‖ = expMulHeightUnit g (1000 / 3 - 36) := norm_neg_I_mul_ofReal _ hE
  apply normalizedTubeChart_mem_middlePieceAwayFromCorners hg .horizontalNeg
  · show -primitiveEighthRoot⁻¹ ≠ 0; exact neg_ne_zero.mpr (inv_ne_zero primitiveEighthRoot_ne_zero)
  · intro h; rw [h, norm_zero] at hn; linarith
  · intro h; rw [h, norm_one] at hn; linarith
  · exact norm_neg_primitiveEighthRoot_inv
  · intro j; fin_cases j
    · simp [cutLevel, GluingData.neighborOffset, hl]; norm_num
    · simp [cutLevel, GluingData.neighborOffset, hl]; norm_num
    · simp [cutLevel, GluingData.neighborOffset]
      have := logNorm_localCoordAtOne_nonneg_of_three_le_norm (w := (sectorEndInHorizontalNegChart g).2) (by rw [hn]; linarith)
      have := hundred_le_heightUnit hP; unfold GluingData.scaledLogNorm; positivity

theorem horizontalNegFoldImage_chart_mem_middlePieceAwayFromCorners : horizontalNegFoldImage g ∈ g.normalizedTubeDomain .horizontalNeg ∧ g.normalizedTubeChart .horizontalNeg (horizontalNegFoldImage g) ∈ g.middlePieceAwayFromCorners := by
  have hP : g.CutoffProfileProperties := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  have hE := expMulHeightUnit_pos (g := g) (1000 / 3 - 36)
  have hbig : 100 ≤ expMulHeightUnit g (1000 / 3 - 36) := le_expMulHeightUnit_of_le hP (by norm_num)
  have hl : g.scaledLogNorm (horizontalNegFoldImage g).2 = -(1000 / 3 - 36) := by
    show g.scaledLogNorm (-I * (((expMulHeightUnit g (1000 / 3 - 36))⁻¹ : ℝ) : ℂ)) = _
    rw [scaledLogNorm_neg_I_mul_ofReal _ (inv_pos.mpr hE), Real.log_inv, expMulHeightUnit, Real.log_exp]; have := hundred_le_heightUnit hP; field_simp
  have hn : ‖(horizontalNegFoldImage g).2‖ = (expMulHeightUnit g (1000 / 3 - 36))⁻¹ := norm_neg_I_mul_ofReal _ (inv_pos.mpr hE)
  have hsm : (expMulHeightUnit g (1000 / 3 - 36))⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ hE (by norm_num)]; norm_num; linarith
  have hpos := inv_pos.mpr hE
  apply normalizedTubeChart_mem_middlePieceAwayFromCorners hg .horizontalNeg
  · show -primitiveEighthRoot⁻¹ ≠ 0; exact neg_ne_zero.mpr (inv_ne_zero primitiveEighthRoot_ne_zero)
  · intro h; rw [h, norm_zero] at hn; linarith
  · intro h; rw [h, norm_one] at hn; linarith
  · exact norm_neg_primitiveEighthRoot_inv
  · intro j; fin_cases j
    · simp [cutLevel, GluingData.neighborOffset, hl]; norm_num
    · simp [cutLevel, GluingData.neighborOffset, hl]; norm_num
    · simp [cutLevel, GluingData.neighborOffset]
      have := logNorm_localCoordAtOne_nonneg_of_norm_le_third (w := (horizontalNegFoldImage g).2) (by rw [hn]; linarith)
      have := hundred_le_heightUnit hP; unfold GluingData.scaledLogNorm; positivity
end
end MonopoleEquations.SectorPaths
