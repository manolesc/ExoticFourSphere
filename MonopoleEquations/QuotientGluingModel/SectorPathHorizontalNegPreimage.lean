import MonopoleEquations.QuotientGluingModel.SectorPathVerticalDeckPreimage
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorPaths
open MonopoleEquations.BubbleGluing

def primitiveEighthRoot : ℂ := Complex.exp (((π / 4 : ℝ) : ℂ) * I)
theorem norm_primitiveEighthRoot : ‖primitiveEighthRoot‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem primitiveEighthRoot_ne_zero : primitiveEighthRoot ≠ 0 := Complex.exp_ne_zero _

theorem eq_neg_one_of_eq_neg_ofReal_of_norm_eq_one {z : ℂ} {a : ℝ} (ha : 0 < a) (h : z = -(a : ℂ)) (hn : ‖z‖ = 1) : z = -1 := by
  rw [h, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hn
  rw [h, hn]; simp

def sectorEndInHorizontalNegChart (g : GluingData) : ComplexTwoSpace := (-primitiveEighthRoot⁻¹, -I * (expMulHeightUnit g (1000 / 3 - 36) : ℂ))

theorem radialTwist_eq_neg_pi_div_two_of_two_le (g : GluingData) {x : ℝ} (h : 2 ≤ x) : g.twists.radialTwist x = -(π / 2) := g.twists.radialTwist_eq_neg_pi_div_two x h
theorem radialTwist_eq_pi_div_two_of_le_neg_two (g : GluingData) {x : ℝ} (h : x ≤ -2) : g.twists.radialTwist x = π / 2 := by
  have h1 := g.twists.radialTwist_neg (-x); rw [neg_neg, g.twists.radialTwist_eq_neg_pi_div_two (-x) (by linarith)] at h1; linarith

theorem logNorm_eq_heightUnit_mul_of_scaledLogNorm_eq {g : GluingData} (hP : g.CutoffProfileProperties) {z : ℂ} {x : ℝ} (h : g.scaledLogNorm z = x) : logNorm z = g.heightUnit * x := by
  have := hundred_le_heightUnit hP; unfold GluingData.scaledLogNorm at h; field_simp at h; linarith

section
variable {g : GluingData} (hg : g.IsAdmissible) [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold]
include hg

theorem exists_horizontalNeg_preimage_sectorNormalizedCoords_one (hd : sectorNormalizedCoords g 1 ∈ g.normalizedTubeDomain .verticalDeck) : ∃ p' ∈ g.normalizedTubeDomain .horizontalNeg,
    g.normalizedTubeChart .horizontalNeg p' = g.normalizedTubeChart .verticalDeck (sectorNormalizedCoords g 1) ∧ p' = sectorEndInHorizontalNegChart g := by
  have hP : g.CutoffProfileProperties := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  have hN : g.TubeNeighborProperties := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  obtain ⟨e0, e1, e2⟩ := neighborOffset_sectorNormalizedCoords_snd hP (s := 1) zero_le_one
  have hl := scaledLogNorm_sectorNormalizedCoords_fst hP (g := g) 1
  obtain ⟨p', hp', he⟩ := hN.exists_normalizedTubeChart_neighbor_eq .verticalDeck 0 (sectorNormalizedCoords g 1) hd (by rw [e0]; norm_num)
  change p' ∈ g.normalizedTubeDomain .horizontalNeg at hp'
  change g.normalizedTubeChart .horizontalNeg p' = _ at he
  refine ⟨p', hp', he, ?_⟩
  have hT : g.normalizedTubeChart .verticalDeck (sectorNormalizedCoords g 1) ∈ tube g.params .horizontalNeg := he ▸ normalizedTubeChart_mem_tube hg hp'
  have hs := inSector_normalizedTubeChart hg 4 hd hT
  obtain ⟨j, hj, hlr, hk⟩ := hN.neighbor_of_normalizedTubeChart_eq .verticalDeck .horizontalNeg (by decide) (sectorNormalizedCoords g 1) hd p' hp' he.symm
  obtain rfl : j = 0 := by revert hj; fin_cases j <;> simp [neighbor]
  obtain ⟨-, -, hkm⟩ := hk 4 _ hs
  rw [hl, e0] at hkm hlr
  simp [logCellCoords] at hkm
  simp [neighborLogRadius] at hlr
  obtain ⟨j', hj', -, hk'⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontalNeg .verticalDeck (by decide) p' hp' (sectorNormalizedCoords g 1) hd he
  obtain rfl : j' = 1 := by revert hj'; fin_cases j' <;> simp [neighbor]
  have hs' : g.InSector 4 (g.normalizedTubeChart .horizontalNeg p') ((g.sectors 4).chart (g.fromNormalized (g.sectors 4).chartFace (sectorNormalizedCoords g 1))) := by
    rw [he]; exact hs
  obtain ⟨-, -, hkm'⟩ := hk' 4 _ hs'
  simp [logCellCoords, hkm.1, hkm.2] at hkm'
  have hlr2 : g.scaledLogNorm p'.2 = 1000 / 3 - 36 := by
    have : g.neighborOffset .horizontalNeg 1 p'.2 = 36 := by linarith [hkm'.1]
    simp only [GluingData.neighborOffset] at this; simp at this; linarith
  have n2 : p'.2 ≠ 0 := hp'.1
  have hn2 := norm_eq_expMulHeightUnit_of_scaledLogNorm_eq hP n2 hlr2
  have hbig : 100 ≤ expMulHeightUnit g (1000 / 3 - 36) := le_expMulHeightUnit_of_le hP (by norm_num)
  have hlg : 2 ≤ logNorm p'.2 := by
    rw [logNorm_eq_heightUnit_mul_of_scaledLogNorm_eq hP hlr2]; have := hundred_le_heightUnit hP; nlinarith
  have hbt := radialTwist_eq_neg_pi_div_two_of_two_le g hlg
  have hpp : cutoffOneSubAtThreePoints p'.2⁻¹ = 1 := by
    apply hP.cutoffOneSub_eq_one_of_norm_le _ (inv_ne_zero n2)
    rw [norm_inv, hn2]; unfold BubbleGluing.cutoffRadius
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have h1ne : p'.1 ≠ 0 := by
    have := hp'.2.2.1; intro h; apply this; simp [GluingData.fromNormalized, h]
  have hn1 : ‖p'.1‖ = 1 := norm_eq_one_of_scaledLogNorm_eq_zero hP h1ne (by linarith)
  have hC := ((hg.1.tubeOverlapsAtCorners .verticalDeck .horizontalNeg (by decide) _ hd.2.2 _ hp'.2.2).mp he.symm)
  rcases hC with hC | hC
  · exact hC.elim
  obtain ⟨hC1, hC2⟩ := hC
  have k1 : Complex.exp (-((g.twists.radialTwist (logNorm p'.2) / 2 : ℝ) : ℂ) * I) = primitiveEighthRoot := by
    rw [hbt]; unfold primitiveEighthRoot; congr 1; push_cast; ring
  have k2 : Complex.exp (-((g.twists.radialTwist (logNorm p'.2) : ℝ) : ℂ) * I) = I := by
    rw [hbt]; push_cast
    rw [show -(-((π : ℂ) / 2)) * I = (π : ℂ) / 2 * I by ring]
    exact Complex.exp_pi_div_two_mul_I
  simp only [GluingData.fromNormalized] at hC1 hC2
  rw [k1, k2, hpp] at hC2
  rw [k2] at hC1
  have hB := (expMulHeightUnit_sectorNormalizedCoords_bounds hP (s := 1) zero_le_one).1
  have hc := Real.exp_pos (-g.depth / 2 - neckProfileAtZero (sectorNormalizedCoords g 1).2)
  set γ : ℝ := expMulHeightUnit g (27 * 1) * Real.exp (-g.depth / 2 - neckProfileAtZero (sectorNormalizedCoords g 1).2) with hγ
  have hγp : 0 < γ := mul_pos (expMulHeightUnit_pos _) hc
  have h3 : (p'.2 * I)⁻¹ = (γ : ℂ) := by
    have hp41 : (sectorNormalizedCoords g 1).1 = -(expMulHeightUnit g (27 * 1) : ℂ) := rfl
    rw [hp41] at hC1; rw [hγ, ofReal_mul]; linear_combination hC1
  have h4 : p'.2 * I = ((γ⁻¹ : ℝ) : ℂ) := by
    rw [← inv_inv (p'.2 * I), h3]; push_cast; ring
  have h5 : p'.2 = -I * ((γ⁻¹ : ℝ) : ℂ) := by
    linear_combination (-I) * h4 + p'.2 * Complex.I_sq
  have h5n : γ⁻¹ = expMulHeightUnit g (1000 / 3 - 36) := by
    rw [← hn2, h5, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hγp)]
  have hv : transitionAtZero (sectorNormalizedCoords g 1).2 = (expMulHeightUnit g (72 - 108 * 1 - 2000 / 3) : ℂ) := transitionAtZero_twoMulDivTwoAdd hB
  rw [hv, h4] at hC2
  have hqd : 0 < g.expNegDepth * γ⁻¹ := mul_pos (Real.exp_pos _) (inv_pos.mpr hγp)
  have h6 : p'.1 * primitiveEighthRoot = -(((expMulHeightUnit g (72 - 108 * 1 - 2000 / 3) / (g.expNegDepth * γ⁻¹)) : ℝ) : ℂ) := by
    have hne : ((g.expNegDepth : ℂ) * ((γ⁻¹ : ℝ) : ℂ)) ≠ 0 := by
      rw [← ofReal_mul]; exact_mod_cast hqd.ne'
    rw [show -(((expMulHeightUnit g (72 - 108 * 1 - 2000 / 3) / (g.expNegDepth * γ⁻¹)) : ℝ) : ℂ) =
      -(expMulHeightUnit g (72 - 108 * 1 - 2000 / 3) : ℂ) / ((g.expNegDepth : ℂ) * ((γ⁻¹ : ℝ) : ℂ)) by push_cast; ring,
      eq_div_iff hne]
    linear_combination hC2
  have h7 : p'.1 * primitiveEighthRoot = -1 := by
    apply eq_neg_one_of_eq_neg_ofReal_of_norm_eq_one (div_pos hB hqd) h6
    rw [norm_mul, hn1, norm_primitiveEighthRoot, one_mul]
  refine Prod.ext ?_ ?_
  · show p'.1 = -primitiveEighthRoot⁻¹
    field_simp [primitiveEighthRoot_ne_zero]; linear_combination h7
  · show p'.2 = -I * (expMulHeightUnit g (1000 / 3 - 36) : ℂ)
    rw [h5, h5n]
end
end MonopoleEquations.SectorPaths
