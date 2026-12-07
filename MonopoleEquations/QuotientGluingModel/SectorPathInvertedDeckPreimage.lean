import MonopoleEquations.QuotientGluingModel.SectorPathHorizontalNegFold
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorPaths
open MonopoleEquations.BubbleGluing

theorem eq_neg_ofReal_norm_of_eq_neg_ofReal {z : ℂ} {a b : ℝ} (ha : 0 < a) (h : z = -(a : ℂ)) (hn : ‖z‖ = b) :
    z = -(b : ℂ) := by
  rw [h, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hn
  rw [h, hn]

theorem eq_ofReal_norm_of_eq_ofReal {z : ℂ} {a b : ℝ} (ha : 0 < a) (h : z = (a : ℂ)) (hn : ‖z‖ = b) :
    z = (b : ℂ) := by
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hn
  rw [h, hn]

section
variable {g : GluingData} (hg : g.IsAdmissible) [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold]
include hg

theorem exists_verticalInvDeck_preimage_horizontalNegFoldImage : ∃ p' ∈ g.normalizedTubeDomain .verticalInvDeck, g.normalizedTubeChart .verticalInvDeck p' = g.normalizedTubeChart .horizontalNeg (horizontalNegFoldImage g) ∧ p' = sectorPath g 0 := by
  have hP : g.CutoffProfileProperties := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  have hN : g.TubeNeighborProperties := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  have hH := (horizontalNegFoldImage_chart_mem_middlePieceAwayFromCorners hg).1
  have hE := expMulHeightUnit_pos (g := g) (1000 / 3 - 36)
  have hbig : 100 ≤ expMulHeightUnit g (1000 / 3 - 36) := le_expMulHeightUnit_of_le hP (by norm_num)
  have hl2 : g.scaledLogNorm (horizontalNegFoldImage g).2 = -(1000 / 3 - 36) := by
    show g.scaledLogNorm (-I * (((expMulHeightUnit g (1000 / 3 - 36))⁻¹ : ℝ) : ℂ)) = _
    rw [scaledLogNorm_neg_I_mul_ofReal _ (inv_pos.mpr hE), Real.log_inv, expMulHeightUnit, Real.log_exp]; have := hundred_le_heightUnit hP
    all_goals field_simp
  have hl1 : g.scaledLogNorm (horizontalNegFoldImage g).1 = 0 := scaledLogNorm_eq_zero_of_norm_eq_one norm_neg_primitiveEighthRoot_inv
  have her : g.neighborOffset .horizontalNeg 0 (horizontalNegFoldImage g).2 = 36 := by simp [GluingData.neighborOffset, hl2]
  obtain ⟨p', hp', he⟩ := hN.exists_normalizedTubeChart_neighbor_eq .horizontalNeg 0 (horizontalNegFoldImage g) hH (by rw [her]; norm_num)
  change p' ∈ g.normalizedTubeDomain .verticalInvDeck at hp'
  change g.normalizedTubeChart .verticalInvDeck p' = _ at he
  refine ⟨p', hp', he, ?_⟩
  have hT : g.normalizedTubeChart .verticalInvDeck p' ∈ tube g.params .horizontalNeg := he ▸ normalizedTubeChart_mem_tube hg hH
  have hs := inSector_normalizedTubeChart hg 5 hp' hT
  obtain ⟨j, hj, hlr, hk⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontalNeg .verticalInvDeck (by decide) (horizontalNegFoldImage g) hH p' hp' he.symm
  obtain rfl : j = 0 := by revert hj; fin_cases j <;> simp [neighbor]
  have hs' : g.InSector 5 (g.normalizedTubeChart .horizontalNeg (horizontalNegFoldImage g)) ((g.sectors 5).chart (g.fromNormalized (g.sectors 5).chartFace p')) := by
    rw [← he]; exact hs
  obtain ⟨-, hk2, hkm⟩ := hk 5 _ hs'
  rw [hl1, her] at hkm hlr
  simp [logCellCoords] at hkm
  simp [neighborLogRadius] at hlr
  have hQ : (g.expNegTwoThirdsDepth : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hk2' : -transitionAtInfinity p'.2 / (g.expNegTwoThirdsDepth : ℂ) ≠ 0 := hk2
  have hvi : transitionAtInfinity p'.2 ≠ 0 := by intro h; apply hk2'; rw [h]; simp
  have hlvi : g.scaledLogNorm (transitionAtInfinity p'.2) = 72 * 0 - 36 - 2000 / 3 := by
    have h1 : g.scaledLogNorm (-transitionAtInfinity p'.2 / (g.expNegTwoThirdsDepth : ℂ)) = -36 := by
      have := hkm.2; exact this
    rw [scaledLogNorm_div _ _ (neg_ne_zero.mpr hvi) hQ, scaledLogNorm_expNegTwoThirdsDepth hP] at h1
    unfold GluingData.scaledLogNorm logNorm at h1 ⊢; rw [norm_neg] at h1; linarith
  have hnvi := norm_eq_expMulHeightUnit_of_scaledLogNorm_eq hP hvi hlvi
  have h1ne : p'.1 ≠ 0 := by
    have := hp'.2.2.1; intro h; apply this; simp [GluingData.fromNormalized, h]
  have hn1 := norm_eq_expMulHeightUnit_of_scaledLogNorm_eq hP h1ne (show g.scaledLogNorm p'.1 = 27 - 27 * 0 by rw [hlr]; norm_num)
  have hC := ((hg.1.tubeOverlapsAtCorners .horizontalNeg .verticalInvDeck (by decide) _ hH.2.2 _ hp'.2.2).mp he.symm)
  rcases hC with hC | hC
  swap; · exact hC.elim
  obtain ⟨hC1, hC2⟩ := hC
  have hlg : logNorm (horizontalNegFoldImage g).2 ≤ -2 := by
    rw [logNorm_eq_heightUnit_mul_of_scaledLogNorm_eq hP hl2]; have := hundred_le_heightUnit hP; nlinarith
  have hbt := radialTwist_eq_pi_div_two_of_le_neg_two g hlg
  have hinv : (horizontalNegFoldImage g).2⁻¹ = I * (expMulHeightUnit g (1000 / 3 - 36) : ℂ) := by
    show (-I * (((expMulHeightUnit g (1000 / 3 - 36))⁻¹ : ℝ) : ℂ))⁻¹ = _
    have hE' : (expMulHeightUnit g (1000 / 3 - 36) : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
    push_cast; field_simp; rw [Complex.I_sq]; ring
  have hpp : cutoffOneSubAtThreePoints (horizontalNegFoldImage g).2⁻¹ = -(I * (expMulHeightUnit g (1000 / 3 - 36) : ℂ)) := by
    rw [hinv]; apply hP.cutoffOneSub_eq_neg_of_le_norm
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE]
    unfold BubbleGluing.cutoffRadius; norm_num; linarith
  have k1 : Complex.exp (-((g.twists.radialTwist (logNorm (horizontalNegFoldImage g).2) / 2 : ℝ) : ℂ) * I) = primitiveEighthRoot⁻¹ := by
    rw [hbt]; unfold primitiveEighthRoot; rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have k2 : Complex.exp (-((g.twists.radialTwist (logNorm (horizontalNegFoldImage g).2) : ℝ) : ℂ) * I) = -I := by
    rw [hbt]
    rw [show -(((π / 2 : ℝ)) : ℂ) * I = -((π : ℂ) / 2 * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  simp only [GluingData.fromNormalized] at hC1 hC2
  rw [k1, hpp] at hC1
  rw [k2] at hC2
  have hvi' : transitionAtInfinity p'.2 = ((g.expNegDepth * expMulHeightUnit g (1000 / 3 - 36) : ℝ) : ℂ) := by
    rw [← hC1]; show -primitiveEighthRoot⁻¹ * (g.expNegDepth : ℂ) * -(I * (expMulHeightUnit g (1000 / 3 - 36) : ℂ)) * primitiveEighthRoot⁻¹ = _
    have h2 : primitiveEighthRoot⁻¹ * primitiveEighthRoot⁻¹ = -I := by rw [← mul_inv, primitiveEighthRoot_mul_self, Complex.inv_I]
    push_cast
    linear_combination (↑g.expNegDepth * I * ↑(expMulHeightUnit g (1000 / 3 - 36))) * h2 - (g.expNegDepth * expMulHeightUnit g (1000 / 3 - 36) : ℂ) * Complex.I_sq
  have hc := Real.exp_pos (-g.depth / 2 - neckProfileAtInfinity p'.2)
  have hp1 : p'.1 = -(((expMulHeightUnit g (1000 / 3 - 36))⁻¹ / Real.exp (-g.depth / 2 - neckProfileAtInfinity p'.2) : ℝ) : ℂ) := by
    have hc' : ((Real.exp (-g.depth / 2 - neckProfileAtInfinity p'.2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have h3 : (horizontalNegFoldImage g).2 * -I = -(((expMulHeightUnit g (1000 / 3 - 36))⁻¹ : ℝ) : ℂ) := by
      show -I * (((expMulHeightUnit g (1000 / 3 - 36))⁻¹ : ℝ) : ℂ) * -I = _
      linear_combination (((expMulHeightUnit g (1000 / 3 - 36))⁻¹ : ℝ) : ℂ) * Complex.I_sq
    rw [h3] at hC2
    have h4 : p'.1 = -((((expMulHeightUnit g (1000 / 3 - 36))⁻¹ : ℝ) : ℂ)) / ((Real.exp (-g.depth / 2 - neckProfileAtInfinity p'.2) : ℝ) : ℂ) := by
      rw [eq_div_iff hc']; linear_combination -hC2
    rw [h4]; push_cast; ring
  refine Prod.ext ?_ ?_
  · show p'.1 = -(expMulHeightUnit g (27 - 27 * 0) : ℂ)
    exact eq_neg_ofReal_norm_of_eq_neg_ofReal (div_pos (inv_pos.mpr hE) hc) hp1 hn1
  · show p'.2 = (halfAddInv (expMulHeightUnit g (72 * 0 - 36 - 2000 / 3)) : ℂ)
    apply eq_halfAddInv_of_transitionAtInfinity_eq (expMulHeightUnit_pos _)
    exact eq_ofReal_norm_of_eq_ofReal (mul_pos (Real.exp_pos _) hE) hvi' hnvi
end
end MonopoleEquations.SectorPaths
