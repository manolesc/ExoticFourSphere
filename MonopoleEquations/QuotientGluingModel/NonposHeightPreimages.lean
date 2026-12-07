import MonopoleEquations.QuotientGluingModel.NonnegHeightPreimages
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorChartSurjectivity

theorem logNorm_pow (a : ℂ) (n : ℕ) : logNorm (a ^ n) = n * logNorm a := by
  unfold logNorm; rw [norm_pow, Real.log_pow]

theorem exists_normalized_preimage_transitionAtZero [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] (g : GluingData) (hadm : g.IsAdmissible) (D : TubeFace)
    (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) (p1 c : ℂ) (hp1 : p1 ≠ 0) (hc : c ≠ 0)
    (hlc : logNorm c ≤ -10) :
    ∃ pN : ComplexTwoSpace, pN.1 ≠ 0 ∧ pN.2 ≠ 0 ∧ pN.2 ≠ 1 ∧ g.fromNormalized D pN = (p1, pN.2) ∧ transitionAtZero pN.2 = c ∧
      g.scaledLogNorm pN.1 = (logNorm p1 + g.depth / 2 + logNorm c / 4) / g.heightUnit ∧ -100 < g.neighborOffset D 1 pN.2 ∧
      -100 < g.neighborOffset D 2 pN.2 ∧ g.neighborOffset D 0 pN.2 = g.scaledLogNorm c + 2000 / 3 := by
  have P := (Fact.out : MonopoleEquations.BubbleGluing.ParameterBoundsHold) g hadm
  obtain ⟨hL, hr0, -, -, -, -⟩ := depth_le_and_logNorm_eq_of_isAdmissible g hadm
  have hr : 0 < g.heightUnit := by rw [hr0]; linarith
  obtain ⟨f0, f1, fv, fX, fvi⟩ := transitionAtZero_two_mul_div_two_add hc (norm_le_one_div_ten_of_logNorm_le hc hlc)
  set f := 2 * c / (2 + c) with hf
  have hrV : neckProfileAtZero f = logNorm c / 4 := by
    unfold neckProfileAtZero
    rw [fv, P.smoothRamp_eq_self_of_le (-logNorm c) (by linarith), P.smoothRamp_eq_zero_of_le _ (by linarith [logNorm_nonneg_of_one_le_norm fX])]; ring
  have he0 : ((Real.exp (g.depth / 2 + neckProfileAtZero f) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hX : 0 ≤ g.scaledLogNorm (localCoordAtOne f) := div_nonneg (logNorm_nonneg_of_one_le_norm fX) hr.le
  have hvi : 0 ≤ g.scaledLogNorm (transitionAtInfinity f) := div_nonneg (logNorm_nonneg_of_one_le_norm fvi) hr.le
  refine ⟨(p1 * ((Real.exp (g.depth / 2 + neckProfileAtZero f) : ℝ) : ℂ), f), mul_ne_zero hp1 he0,
    f0, f1, ?_, fv, ?_, ?_, ?_, ?_⟩
  · rcases hD with rfl | rfl | rfl <;> simp only [GluingData.fromNormalized] <;> rw [mul_assoc, ofReal_exp_mul_ofReal_exp_neg_eq_one, mul_one]
  · unfold GluingData.scaledLogNorm; rw [logNorm_mul hp1 he0, logNorm_ofReal_exp, hrV]; ring
  · rcases hD with rfl | rfl | rfl <;> simp [GluingData.neighborOffset] <;> linarith
  · rcases hD with rfl | rfl | rfl <;> simp [GluingData.neighborOffset] <;> linarith
  · rcases hD with rfl | rfl | rfl <;> simp [GluingData.neighborOffset, fv]

theorem exists_normalized_preimage_transitionAtInfinity [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] (g : GluingData) (hadm : g.IsAdmissible) (p1 c : ℂ) (hp1 : p1 ≠ 0) (hc : c ≠ 0)
    (hlc : logNorm c ≤ -10) :
    ∃ pN : ComplexTwoSpace, pN.1 ≠ 0 ∧ pN.2 ≠ 0 ∧ pN.2 ≠ 1 ∧ g.fromNormalized .verticalInvDeck pN = (p1, pN.2) ∧ transitionAtInfinity pN.2 = c ∧
      g.scaledLogNorm pN.1 = (logNorm p1 + g.depth / 2 + logNorm c / 4) / g.heightUnit ∧ -100 < g.neighborOffset .verticalInvDeck 0 pN.2 ∧
      -100 < g.neighborOffset .verticalInvDeck 2 pN.2 ∧ g.neighborOffset .verticalInvDeck 1 pN.2 = g.scaledLogNorm c + 2000 / 3 := by
  have P := (Fact.out : MonopoleEquations.BubbleGluing.ParameterBoundsHold) g hadm
  obtain ⟨hL, hr0, -, -, -, -⟩ := depth_le_and_logNorm_eq_of_isAdmissible g hadm
  have hr : 0 < g.heightUnit := by rw [hr0]; linarith
  obtain ⟨f0, f1, fv, fX, fv0⟩ := transitionAtInfinity_two_add_div_two_mul hc (norm_le_one_div_ten_of_logNorm_le hc hlc)
  set f := (2 + c) / (2 * c) with hf
  have hr45 : neckProfileAtInfinity f = logNorm c / 4 := by
    unfold neckProfileAtInfinity
    rw [fv, P.smoothRamp_eq_self_of_le (-logNorm c) (by linarith), P.smoothRamp_eq_zero_of_le _ (by linarith [logNorm_nonneg_of_one_le_norm fX])]; ring
  have he0 : ((Real.exp (g.depth / 2 + neckProfileAtInfinity f) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hX : 0 ≤ g.scaledLogNorm (localCoordAtOne f) := div_nonneg (logNorm_nonneg_of_one_le_norm fX) hr.le
  have hv0 : 0 ≤ g.scaledLogNorm (transitionAtZero f) := div_nonneg (logNorm_nonneg_of_one_le_norm fv0) hr.le
  refine ⟨(p1 * ((Real.exp (g.depth / 2 + neckProfileAtInfinity f) : ℝ) : ℂ), f), mul_ne_zero hp1 he0,
    f0, f1, ?_, fv, ?_, ?_, ?_, ?_⟩
  · simp only [GluingData.fromNormalized]; rw [mul_assoc, ofReal_exp_mul_ofReal_exp_neg_eq_one, mul_one]
  · unfold GluingData.scaledLogNorm; rw [logNorm_mul hp1 he0, logNorm_ofReal_exp, hr45]; ring
  · simp [GluingData.neighborOffset]; linarith
  · simp [GluingData.neighborOffset]; linarith
  · simp [GluingData.neighborOffset, fv]

theorem sectors_one_chart (g : GluingData) : (g.sectors 1).chart = fun p : ComplexTwoSpace => (-g.expNegDepth / (g.expNegTwoThirdsDepth * p.1), g.expNegDepth ^ 2 / (g.expNegTwoThirdsDepth * p.1 ^ 2 * transitionAtZero p.2)) := rfl
theorem sectors_two_chart (g : GluingData) : (g.sectors 2).chart = fun p : ComplexTwoSpace => (-g.expNegDepth / (g.expNegTwoThirdsDepth * conj p.1), -conj (transitionAtZero p.2) / g.expNegTwoThirdsDepth) := rfl
theorem sectors_four_chart (g : GluingData) : (g.sectors 4).chart = fun p : ComplexTwoSpace =>
    (-g.expNegDepth / (g.expNegTwoThirdsDepth * conj p.1), -g.expNegDepth ^ 2 / (g.expNegTwoThirdsDepth * conj p.1 ^ 2 * conj (transitionAtZero p.2))) := rfl
theorem sectors_five_chart (g : GluingData) : (g.sectors 5).chart = fun p : ComplexTwoSpace => (-g.expNegDepth / (g.expNegTwoThirdsDepth * p.1), -transitionAtInfinity p.2 / g.expNegTwoThirdsDepth) := rfl

theorem conj_ne_zero_of_ne_zero {z : ℂ} (h : z ≠ 0) : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 h

theorem exists_sectorGluing_firstEnd_of_two_mul_add_nonpos [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold] (g : GluingData) (hadm : g.IsAdmissible)
    (b : LabeledPiece × ComplexTwoSpace) (hb1 : b.1.1 = .firstEnd) (hK : b.2 ∈ g.endDomain) (hka : 30 < g.scaledLogNormRadius b.2)
    (h1 : 2 * g.scaledLogNorm b.2.1 + g.scaledLogNorm b.2.2 ≤ 0) (h2 : g.scaledLogNorm b.2.2 ≤ g.scaledLogNorm b.2.1) :
    ∃ a, g.SectorGluing a b ∧ a.2 ∈ g.setOfLogRadiusGe 0 := by
  have m := abs_scaledLogNorm_lt_forty_of_mem_endDomain g b.2 hK
  rw [abs_lt, abs_lt] at m
  obtain ⟨hL, hr0, hQ, hQ0, hq, hq0⟩ := depth_le_and_logNorm_eq_of_isAdmissible g hadm
  obtain ⟨k1, k2, hk40⟩ := hK
  have l1 := logNorm_eq_scaledLogNorm_mul_heightUnit g hL b.2.1
  have l2 := logNorm_eq_scaledLogNorm_mul_heightUnit g hL b.2.2
  have hp1 : -(g.expNegDepth : ℂ) / ((g.expNegTwoThirdsDepth : ℂ) * b.2.1) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 hq0) (mul_ne_zero hQ0 k1)
  have hc : (g.expNegTwoThirdsDepth : ℂ) * b.2.1 ^ 2 / b.2.2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hQ0 (pow_ne_zero 2 k1)) k2
  have lp : logNorm (-(g.expNegDepth : ℂ) / ((g.expNegTwoThirdsDepth : ℂ) * b.2.1)) = -g.depth / 3 - logNorm b.2.1 := by
    rw [logNorm_div (neg_ne_zero.2 hq0) (mul_ne_zero hQ0 k1), logNorm_neg, logNorm_mul hQ0 k1, hq, hQ]; ring
  have lc : logNorm ((g.expNegTwoThirdsDepth : ℂ) * b.2.1 ^ 2 / b.2.2) = -2 * g.depth / 3 + 2 * logNorm b.2.1 - logNorm b.2.2 := by
    rw [logNorm_div (mul_ne_zero hQ0 (pow_ne_zero 2 k1)) k2, logNorm_mul hQ0 (pow_ne_zero 2 k1), logNorm_pow, hQ]
    push_cast; ring
  have hlc : logNorm ((g.expNegTwoThirdsDepth : ℂ) * b.2.1 ^ 2 / b.2.2) ≤ -10 := by rw [lc, l1, l2, hr0]; nlinarith
  obtain ⟨pN, p1, p2, p3, hn, hv, hlr, e1, e2, e0⟩ :=
    exists_normalized_preimage_transitionAtZero g hadm .vertical (Or.inl rfl) _ _ hp1 hc hlc
  have hr : g.scaledLogNorm pN.1 = -(g.scaledLogNorm b.2.1 / 2 + g.scaledLogNorm b.2.2 / 4) := by
    rw [hlr, lp, lc]; unfold GluingData.scaledLogNorm; ring
  have he : g.neighborOffset .vertical 0 pN.2 = 2 * g.scaledLogNorm b.2.1 - g.scaledLogNorm b.2.2 := by
    rw [e0]; unfold GluingData.scaledLogNorm; rw [lc, hr0]; field_simp; ring
  refine exists_sectorGluing_of_chart_eq g hadm 1 0 rfl (by show TubeFace.vertical ≠ .horizontalNegDeck; decide) b hb1 ⟨k1, k2, hk40⟩ hka pN
    p1 p2 p3 (by rw [hr]; linarith) (by rw [hr]; linarith) ?_
    (by show g.neighborOffset .vertical 0 pN.2 < 100; rw [he]; linarith) ?_ ?_
  · intro j; fin_cases j
    · show -100 < g.neighborOffset .vertical 0 pN.2; rw [he]; linarith
    · exact e1
    · exact e2
  · show 0 ≤ neighborLogRadius .vertical 0 (g.scaledLogNorm pN.1) (g.neighborOffset .vertical 0 pN.2)
    rw [hr, he]; simp [neighborLogRadius]; linarith
  · rw [sectors_one_chart]; show ((_ : ℂ), (_ : ℂ)) = b.2
    rw [show (g.sectors 1).chartFace = .vertical from rfl, hn]; simp only; rw [hv]; ext <;> simp only <;> field_simp

theorem exists_sectorGluing_secondEnd_of_two_mul_add_nonpos [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold] (g : GluingData) (hadm : g.IsAdmissible)
    (b : LabeledPiece × ComplexTwoSpace) (hb1 : b.1.1 = .secondEnd) (hK : b.2 ∈ g.endDomain) (hka : 30 < g.scaledLogNormRadius b.2)
    (h1 : 2 * g.scaledLogNorm b.2.1 + g.scaledLogNorm b.2.2 ≤ 0) (h2 : g.scaledLogNorm b.2.2 ≤ g.scaledLogNorm b.2.1) :
    ∃ a, g.SectorGluing a b ∧ a.2 ∈ g.setOfLogRadiusGe 0 := by
  have m := abs_scaledLogNorm_lt_forty_of_mem_endDomain g b.2 hK
  rw [abs_lt, abs_lt] at m
  obtain ⟨hL, hr0, hQ, hQ0, hq, hq0⟩ := depth_le_and_logNorm_eq_of_isAdmissible g hadm
  obtain ⟨k1, k2, hk40⟩ := hK
  have l1 := logNorm_eq_scaledLogNorm_mul_heightUnit g hL b.2.1
  have l2 := logNorm_eq_scaledLogNorm_mul_heightUnit g hL b.2.2
  have c1 := conj_ne_zero_of_ne_zero k1
  have c2 := conj_ne_zero_of_ne_zero k2
  have hp1 : -(g.expNegDepth : ℂ) / ((g.expNegTwoThirdsDepth : ℂ) * conj b.2.1) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 hq0) (mul_ne_zero hQ0 c1)
  have hc0 : (g.expNegTwoThirdsDepth : ℂ) * conj b.2.1 ^ 2 / conj b.2.2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hQ0 (pow_ne_zero 2 c1)) c2
  have hc : -((g.expNegTwoThirdsDepth : ℂ) * conj b.2.1 ^ 2 / conj b.2.2) ≠ 0 := neg_ne_zero.2 hc0
  have lp : logNorm (-(g.expNegDepth : ℂ) / ((g.expNegTwoThirdsDepth : ℂ) * conj b.2.1)) = -g.depth / 3 - logNorm b.2.1 := by
    rw [logNorm_div (neg_ne_zero.2 hq0) (mul_ne_zero hQ0 c1), logNorm_neg, logNorm_mul hQ0 c1, hq, hQ, logNorm_conj]
    ring
  have lc : logNorm (-((g.expNegTwoThirdsDepth : ℂ) * conj b.2.1 ^ 2 / conj b.2.2)) =
      -2 * g.depth / 3 + 2 * logNorm b.2.1 - logNorm b.2.2 := by
    rw [logNorm_neg, logNorm_div (mul_ne_zero hQ0 (pow_ne_zero 2 c1)) c2, logNorm_mul hQ0 (pow_ne_zero 2 c1),
      logNorm_pow, hQ, logNorm_conj, logNorm_conj]
    push_cast; ring
  have hlc : logNorm (-((g.expNegTwoThirdsDepth : ℂ) * conj b.2.1 ^ 2 / conj b.2.2)) ≤ -10 := by
    rw [lc, l1, l2, hr0]; nlinarith
  obtain ⟨pN, p1, p2, p3, hn, hv, hlr, e1, e2, e0⟩ :=
    exists_normalized_preimage_transitionAtZero g hadm .verticalDeck (Or.inr (Or.inl rfl)) _ _ hp1 hc hlc
  have hr : g.scaledLogNorm pN.1 = -(g.scaledLogNorm b.2.1 / 2 + g.scaledLogNorm b.2.2 / 4) := by
    rw [hlr, lp, lc]; unfold GluingData.scaledLogNorm; ring
  have he : g.neighborOffset .verticalDeck 0 pN.2 = 2 * g.scaledLogNorm b.2.1 - g.scaledLogNorm b.2.2 := by
    rw [e0]; unfold GluingData.scaledLogNorm; rw [lc, hr0]; field_simp; ring
  refine exists_sectorGluing_of_chart_eq g hadm 4 0 rfl (by show TubeFace.verticalDeck ≠ .horizontalNeg; decide) b hb1 ⟨k1, k2, hk40⟩ hka pN
    p1 p2 p3 (by rw [hr]; linarith) (by rw [hr]; linarith) ?_
    (by show g.neighborOffset .verticalDeck 0 pN.2 < 100; rw [he]; linarith) ?_ ?_
  · intro j; fin_cases j
    · show -100 < g.neighborOffset .verticalDeck 0 pN.2; rw [he]; linarith
    · exact e1
    · exact e2
  · show 0 ≤ neighborLogRadius .verticalDeck 0 (g.scaledLogNorm pN.1) (g.neighborOffset .verticalDeck 0 pN.2)
    rw [hr, he]; simp [neighborLogRadius]; linarith
  · rw [sectors_four_chart]; show ((_ : ℂ), (_ : ℂ)) = b.2
    rw [show (g.sectors 4).chartFace = .verticalDeck from rfl, hn]; simp only; rw [hv]
    simp only [map_div₀, map_neg, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj]
    ext <;> simp only <;> field_simp

theorem exists_sectorGluing_firstEnd_of_sub_div_four_nonpos [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold] (g : GluingData) (hadm : g.IsAdmissible)
    (b : LabeledPiece × ComplexTwoSpace) (hb1 : b.1.1 = .firstEnd) (hK : b.2 ∈ g.endDomain) (hka : 30 < g.scaledLogNormRadius b.2)
    (h1 : g.scaledLogNorm b.2.1 - g.scaledLogNorm b.2.2 / 4 ≤ 0) (h2 : g.scaledLogNorm b.2.1 ≤ g.scaledLogNorm b.2.2) :
    ∃ a, g.SectorGluing a b ∧ a.2 ∈ g.setOfLogRadiusGe 0 := by
  have m := abs_scaledLogNorm_lt_forty_of_mem_endDomain g b.2 hK
  rw [abs_lt, abs_lt] at m
  obtain ⟨hL, hr0, hQ, hQ0, hq, hq0⟩ := depth_le_and_logNorm_eq_of_isAdmissible g hadm
  obtain ⟨k1, k2, hk40⟩ := hK
  have l2 := logNorm_eq_scaledLogNorm_mul_heightUnit g hL b.2.2
  have c1 := conj_ne_zero_of_ne_zero k1
  have c2 := conj_ne_zero_of_ne_zero k2
  have hp1 : -(g.expNegDepth : ℂ) / ((g.expNegTwoThirdsDepth : ℂ) * conj b.2.1) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 hq0) (mul_ne_zero hQ0 c1)
  have hc : -((g.expNegTwoThirdsDepth : ℂ) * conj b.2.2) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hQ0 c2)
  have lp : logNorm (-(g.expNegDepth : ℂ) / ((g.expNegTwoThirdsDepth : ℂ) * conj b.2.1)) = -g.depth / 3 - logNorm b.2.1 := by
    rw [logNorm_div (neg_ne_zero.2 hq0) (mul_ne_zero hQ0 c1), logNorm_neg, logNorm_mul hQ0 c1, hq, hQ, logNorm_conj]
    ring
  have lc : logNorm (-((g.expNegTwoThirdsDepth : ℂ) * conj b.2.2)) = -2 * g.depth / 3 + logNorm b.2.2 := by
    rw [logNorm_neg, logNorm_mul hQ0 c2, hQ, logNorm_conj]
  have hlc : logNorm (-((g.expNegTwoThirdsDepth : ℂ) * conj b.2.2)) ≤ -10 := by rw [lc, l2, hr0]; nlinarith
  obtain ⟨pN, p1, p2, p3, hn, hv, hlr, e1, e2, e0⟩ :=
    exists_normalized_preimage_transitionAtZero g hadm .verticalInv (Or.inr (Or.inr rfl)) _ _ hp1 hc hlc
  have hr : g.scaledLogNorm pN.1 = g.scaledLogNorm b.2.2 / 4 - g.scaledLogNorm b.2.1 := by
    rw [hlr, lp, lc]; unfold GluingData.scaledLogNorm; ring
  have he : g.neighborOffset .verticalInv 0 pN.2 = g.scaledLogNorm b.2.2 := by
    rw [e0]; unfold GluingData.scaledLogNorm; rw [lc, hr0]; field_simp; ring
  refine exists_sectorGluing_of_chart_eq g hadm 2 0 rfl (by show TubeFace.verticalInv ≠ .horizontal; decide) b hb1 ⟨k1, k2, hk40⟩ hka pN
    p1 p2 p3 (by rw [hr]; linarith) (by rw [hr]; linarith) ?_
    (by show g.neighborOffset .verticalInv 0 pN.2 < 100; rw [he]; linarith) ?_ ?_
  · intro j; fin_cases j
    · show -100 < g.neighborOffset .verticalInv 0 pN.2; rw [he]; linarith
    · exact e1
    · exact e2
  · show 0 ≤ neighborLogRadius .verticalInv 0 (g.scaledLogNorm pN.1) (g.neighborOffset .verticalInv 0 pN.2)
    rw [hr, he]; simp [neighborLogRadius]; linarith
  · rw [sectors_two_chart]; show ((_ : ℂ), (_ : ℂ)) = b.2
    rw [show (g.sectors 2).chartFace = .verticalInv from rfl, hn]; simp only; rw [hv]
    simp only [map_div₀, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ext <;> simp only <;> field_simp

theorem exists_sectorGluing_secondEnd_of_sub_div_four_nonpos [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold] (g : GluingData) (hadm : g.IsAdmissible)
    (b : LabeledPiece × ComplexTwoSpace) (hb1 : b.1.1 = .secondEnd) (hK : b.2 ∈ g.endDomain) (hka : 30 < g.scaledLogNormRadius b.2)
    (h1 : g.scaledLogNorm b.2.1 - g.scaledLogNorm b.2.2 / 4 ≤ 0) (h2 : g.scaledLogNorm b.2.1 ≤ g.scaledLogNorm b.2.2) :
    ∃ a, g.SectorGluing a b ∧ a.2 ∈ g.setOfLogRadiusGe 0 := by
  have m := abs_scaledLogNorm_lt_forty_of_mem_endDomain g b.2 hK
  rw [abs_lt, abs_lt] at m
  obtain ⟨hL, hr0, hQ, hQ0, hq, hq0⟩ := depth_le_and_logNorm_eq_of_isAdmissible g hadm
  obtain ⟨k1, k2, hk40⟩ := hK
  have l2 := logNorm_eq_scaledLogNorm_mul_heightUnit g hL b.2.2
  have hp1 : -(g.expNegDepth : ℂ) / ((g.expNegTwoThirdsDepth : ℂ) * b.2.1) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 hq0) (mul_ne_zero hQ0 k1)
  have hc : -((g.expNegTwoThirdsDepth : ℂ) * b.2.2) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hQ0 k2)
  have lp : logNorm (-(g.expNegDepth : ℂ) / ((g.expNegTwoThirdsDepth : ℂ) * b.2.1)) = -g.depth / 3 - logNorm b.2.1 := by
    rw [logNorm_div (neg_ne_zero.2 hq0) (mul_ne_zero hQ0 k1), logNorm_neg, logNorm_mul hQ0 k1, hq, hQ]; ring
  have lc : logNorm (-((g.expNegTwoThirdsDepth : ℂ) * b.2.2)) = -2 * g.depth / 3 + logNorm b.2.2 := by
    rw [logNorm_neg, logNorm_mul hQ0 k2, hQ]
  have hlc : logNorm (-((g.expNegTwoThirdsDepth : ℂ) * b.2.2)) ≤ -10 := by rw [lc, l2, hr0]; nlinarith
  obtain ⟨pN, p1, p2, p3, hn, hv, hlr, e0, e2, e1⟩ := exists_normalized_preimage_transitionAtInfinity g hadm _ _ hp1 hc hlc
  have hr : g.scaledLogNorm pN.1 = g.scaledLogNorm b.2.2 / 4 - g.scaledLogNorm b.2.1 := by
    rw [hlr, lp, lc]; unfold GluingData.scaledLogNorm; ring
  have he : g.neighborOffset .verticalInvDeck 1 pN.2 = g.scaledLogNorm b.2.2 := by
    rw [e1]; unfold GluingData.scaledLogNorm; rw [lc, hr0]; field_simp; ring
  refine exists_sectorGluing_of_chart_eq g hadm 5 1 rfl (by show TubeFace.verticalInvDeck ≠ .horizontalNeg; decide) b hb1 ⟨k1, k2, hk40⟩ hka pN
    p1 p2 p3 (by rw [hr]; linarith) (by rw [hr]; linarith) ?_
    (by show g.neighborOffset .verticalInvDeck 1 pN.2 < 100; rw [he]; linarith) ?_ ?_
  · intro j; fin_cases j
    · exact e0
    · show -100 < g.neighborOffset .verticalInvDeck 1 pN.2; rw [he]; linarith
    · exact e2
  · show 0 ≤ neighborLogRadius .verticalInvDeck 1 (g.scaledLogNorm pN.1) (g.neighborOffset .verticalInvDeck 1 pN.2)
    rw [hr, he]; simp [neighborLogRadius]; linarith
  · rw [sectors_five_chart]; show ((_ : ℂ), (_ : ℂ)) = b.2
    rw [show (g.sectors 5).chartFace = .verticalInvDeck from rfl, hn]; simp only; rw [hv]
    ext <;> simp only <;> field_simp

end MonopoleEquations.SectorChartSurjectivity
