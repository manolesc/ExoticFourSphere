import MonopoleEquations.QuotientGluingModel.LogNormChartIdentities
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorChartSurjectivity

theorem depth_le_and_logNorm_eq_of_isAdmissible [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] (g : GluingData) (hadm : g.IsAdmissible) :
    100000 ≤ g.depth ∧ g.heightUnit = g.depth / 1000 ∧ logNorm (g.expNegTwoThirdsDepth : ℂ) = -2 * g.depth / 3 ∧ (g.expNegTwoThirdsDepth : ℂ) ≠ 0 ∧
      logNorm (g.expNegDepth : ℂ) = -g.depth ∧ (g.expNegDepth : ℂ) ≠ 0 := by
  have P := (Fact.out : MonopoleEquations.BubbleGluing.ParameterBoundsHold) g hadm
  refine ⟨P.depth_ge, rfl, logNorm_ofReal_exp _, ?_, logNorm_ofReal_exp _, ?_⟩
  · exact_mod_cast (Real.exp_pos _).ne'
  · exact_mod_cast (Real.exp_pos _).ne'

theorem logNorm_eq_scaledLogNorm_mul_heightUnit (g : GluingData) (hL : 100000 ≤ g.depth) (z : ℂ) : logNorm z = g.scaledLogNorm z * g.heightUnit := by
  have : g.heightUnit ≠ 0 := by unfold GluingData.heightUnit; intro h; linarith
  unfold GluingData.scaledLogNorm; field_simp

theorem abs_scaledLogNorm_lt_forty_of_mem_endDomain (g : GluingData) (κ : ComplexTwoSpace) (hK : κ ∈ g.endDomain) : |g.scaledLogNorm κ.1| < 40 ∧ |g.scaledLogNorm κ.2| < 40 := by
  obtain ⟨-, -, h⟩ := hK
  unfold GluingData.scaledLogNormRadius at h
  have a1 := norm_fst_le ((g.scaledLogNorm κ.1, g.scaledLogNorm κ.2) : ℝ × ℝ)
  have a2 := norm_snd_le ((g.scaledLogNorm κ.1, g.scaledLogNorm κ.2) : ℝ × ℝ)
  simp only [Real.norm_eq_abs] at a1 a2
  exact ⟨by linarith, by linarith⟩

theorem ofReal_exp_mul_ofReal_exp_neg_eq_one (L r : ℝ) :
    ((Real.exp (L / 2 + r) : ℝ) : ℂ) * ((Real.exp (-L / 2 - r) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf; simp

theorem exists_normalized_preimage_localCoordAtOne [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] (g : GluingData) (hadm : g.IsAdmissible) (D : TubeFace) (hD : D = .vertical ∨ D = .verticalInv)
    (κ : ComplexTwoSpace) (k1 : κ.1 ≠ 0) (k2 : κ.2 ≠ 0) (_m1 : |g.scaledLogNorm κ.1| < 40) (m2 : |g.scaledLogNorm κ.2| < 40) :
    ∃ pN : ComplexTwoSpace, pN.1 ≠ 0 ∧ pN.2 ≠ 0 ∧ pN.2 ≠ 1 ∧ g.fromNormalized D pN = ((g.expNegTwoThirdsDepth : ℂ) * κ.1, pN.2) ∧
      localCoordAtOne pN.2 = (g.expNegTwoThirdsDepth : ℂ) * κ.2 ∧ g.scaledLogNorm pN.1 = g.scaledLogNorm κ.1 - g.scaledLogNorm κ.2 / 4 ∧
      (∀ j, -100 < g.neighborOffset D j pN.2) ∧ g.neighborOffset D 2 pN.2 = g.scaledLogNorm κ.2 := by
  have P := (Fact.out : MonopoleEquations.BubbleGluing.ParameterBoundsHold) g hadm
  obtain ⟨hL, hr0, hQ, hQ0, -, -⟩ := depth_le_and_logNorm_eq_of_isAdmissible g hadm
  have hr : 0 < g.heightUnit := by rw [hr0]; linarith
  have l2 := logNorm_eq_scaledLogNorm_mul_heightUnit g hL κ.2
  rw [abs_lt] at m2
  have ha0 : (g.expNegTwoThirdsDepth : ℂ) * κ.2 ≠ 0 := mul_ne_zero hQ0 k2
  have hla : logNorm ((g.expNegTwoThirdsDepth : ℂ) * κ.2) = -2 * g.depth / 3 + logNorm κ.2 := by rw [logNorm_mul hQ0 k2, hQ]
  have hla' : logNorm ((g.expNegTwoThirdsDepth : ℂ) * κ.2) ≤ -10 := by rw [hla, l2, hr0]; nlinarith
  obtain ⟨f0, f1, fX, fv0, fvi⟩ := localCoordAtOne_two_add_div_two_sub ha0 (norm_le_one_div_ten_of_logNorm_le ha0 hla')
  set f := (2 + (g.expNegTwoThirdsDepth : ℂ) * κ.2) / (2 - (g.expNegTwoThirdsDepth : ℂ) * κ.2) with hf
  have hrV : neckProfileAtZero f = -logNorm ((g.expNegTwoThirdsDepth : ℂ) * κ.2) / 4 := by
    unfold neckProfileAtZero
    rw [fX, P.smoothRamp_eq_self_of_le _ (by linarith), P.smoothRamp_eq_zero_of_le _ (by linarith [logNorm_nonneg_of_one_le_norm fv0])]; ring
  have hp1 : (g.expNegTwoThirdsDepth : ℂ) * κ.1 ≠ 0 := mul_ne_zero hQ0 k1
  have he0 : ((Real.exp (g.depth / 2 + neckProfileAtZero f) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hv0 : 0 ≤ g.scaledLogNorm (transitionAtZero f) := div_nonneg (logNorm_nonneg_of_one_le_norm fv0) hr.le
  have hvi : 0 ≤ g.scaledLogNorm (transitionAtInfinity f) := div_nonneg (logNorm_nonneg_of_one_le_norm fvi) hr.le
  have hX : g.scaledLogNorm (localCoordAtOne f) = g.scaledLogNorm κ.2 - 2000 / 3 := by
    unfold GluingData.scaledLogNorm; rw [fX, hla, hr0]; field_simp; ring
  refine ⟨((g.expNegTwoThirdsDepth : ℂ) * κ.1 * ((Real.exp (g.depth / 2 + neckProfileAtZero f) : ℝ) : ℂ), f), mul_ne_zero hp1 he0,
    f0, f1, ?_, fX, ?_, ?_, ?_⟩
  · rcases hD with rfl | rfl <;> simp only [GluingData.fromNormalized] <;> rw [mul_assoc, ofReal_exp_mul_ofReal_exp_neg_eq_one, mul_one]
  · unfold GluingData.scaledLogNorm; rw [logNorm_mul hp1 he0, logNorm_ofReal_exp, logNorm_mul hQ0 k1, hQ, hrV, hla]; ring
  · intro j; rcases hD with rfl | rfl <;> fin_cases j <;> simp [GluingData.neighborOffset, hX] <;> linarith
  · rcases hD with rfl | rfl <;> simp [GluingData.neighborOffset, hX]

theorem exists_sectorGluing_firstEnd_of_nonneg [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold] (g : GluingData) (hadm : g.IsAdmissible)
    (b : LabeledPiece × ComplexTwoSpace) (hb1 : b.1.1 = .firstEnd) (hK : b.2 ∈ g.endDomain) (hka : 30 < g.scaledLogNormRadius b.2)
    (h1 : 0 ≤ g.scaledLogNorm b.2.1 - g.scaledLogNorm b.2.2 / 4) (h2 : 0 ≤ 2 * g.scaledLogNorm b.2.1 + g.scaledLogNorm b.2.2) :
    ∃ a, g.SectorGluing a b ∧ a.2 ∈ g.setOfLogRadiusGe 0 := by
  have m := abs_scaledLogNorm_lt_forty_of_mem_endDomain g b.2 hK
  rw [abs_lt, abs_lt] at m
  obtain ⟨pN, p1, p2, p3, hn, hX, hlr, her, her2⟩ :=
    exists_normalized_preimage_localCoordAtOne g hadm .verticalInv (Or.inr rfl) b.2 hK.1 hK.2.1 (abs_lt.2 m.1) (abs_lt.2 m.2)
  obtain ⟨-, -, -, hQ0, -, -⟩ := depth_le_and_logNorm_eq_of_isAdmissible g hadm
  refine exists_sectorGluing_of_chart_eq g hadm 0 2 rfl (by show TubeFace.verticalInv ≠ .verticalInvDeck; decide) b hb1 hK hka pN p1 p2 p3
    (by rw [hlr]; linarith) (by rw [hlr]; linarith) her
    (by show g.neighborOffset .verticalInv 2 pN.2 < 100; rw [her2]; linarith) ?_ ?_
  · show 0 ≤ neighborLogRadius .verticalInv 2 (g.scaledLogNorm pN.1) (g.neighborOffset .verticalInv 2 pN.2)
    rw [hlr, her2]; simp [neighborLogRadius]; linarith
  · show ((g.fromNormalized .verticalInv pN).1 / (g.expNegTwoThirdsDepth : ℂ), localCoordAtOne (g.fromNormalized .verticalInv pN).2 / (g.expNegTwoThirdsDepth : ℂ)) = b.2
    rw [hn]; simp only; rw [hX]; ext <;> field_simp

theorem exists_sectorGluing_secondEnd_of_nonneg [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold] (g : GluingData) (hadm : g.IsAdmissible)
    (b : LabeledPiece × ComplexTwoSpace) (hb1 : b.1.1 = .secondEnd) (hK : b.2 ∈ g.endDomain) (hka : 30 < g.scaledLogNormRadius b.2)
    (h1 : 0 ≤ g.scaledLogNorm b.2.1 - g.scaledLogNorm b.2.2 / 4) (h2 : 0 ≤ 2 * g.scaledLogNorm b.2.1 + g.scaledLogNorm b.2.2) :
    ∃ a, g.SectorGluing a b ∧ a.2 ∈ g.setOfLogRadiusGe 0 := by
  have m := abs_scaledLogNorm_lt_forty_of_mem_endDomain g b.2 hK
  rw [abs_lt, abs_lt] at m
  obtain ⟨pN, p1, p2, p3, hn, hX, hlr, her, her2⟩ :=
    exists_normalized_preimage_localCoordAtOne g hadm .vertical (Or.inl rfl) b.2 hK.1 hK.2.1 (abs_lt.2 m.1) (abs_lt.2 m.2)
  obtain ⟨-, -, -, hQ0, -, -⟩ := depth_le_and_logNorm_eq_of_isAdmissible g hadm
  refine exists_sectorGluing_of_chart_eq g hadm 3 2 rfl (by show TubeFace.vertical ≠ .verticalDeck; decide) b hb1 hK hka pN p1 p2 p3
    (by rw [hlr]; linarith) (by rw [hlr]; linarith) her
    (by show g.neighborOffset .vertical 2 pN.2 < 100; rw [her2]; linarith) ?_ ?_
  · show 0 ≤ neighborLogRadius .vertical 2 (g.scaledLogNorm pN.1) (g.neighborOffset .vertical 2 pN.2)
    rw [hlr, her2]; simp [neighborLogRadius]; linarith
  · show ((g.fromNormalized .vertical pN).1 / (g.expNegTwoThirdsDepth : ℂ), localCoordAtOne (g.fromNormalized .vertical pN).2 / (g.expNegTwoThirdsDepth : ℂ)) = b.2
    rw [hn]; simp only; rw [hX]; ext <;> field_simp

end MonopoleEquations.SectorChartSurjectivity
