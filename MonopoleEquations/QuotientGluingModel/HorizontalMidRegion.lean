import MonopoleEquations.QuotientGluingModel.HorizontalMidRegionContinuity
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalMidRegion
open MonopoleEquations.BubbleGluing

theorem arg_neg_neg_one_div_conj_div_eq_zero {x : ℂ} (hx : x ≠ 0) : arg (-(-1 / conj x) / x) = 0 := by
  have e : conj x * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [neg_div (conj x) 1, neg_neg, div_div, e, one_div, ← ofReal_inv]
  exact arg_ofReal_of_nonneg (by positivity)

end MonopoleEquations.HorizontalMidRegion

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.HorizontalMidRegion in
theorem midHorizontalPairs_holds [Fact BasicCutoffProperties] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] :
    MidHorizontalPairs := by
  intro g hg C X _ _ _ M
  refine ⟨tubeZCoord g, reflectedTubeZCoord g, continuousOn_tubeZCoord hg, continuousOn_reflectedTubeZCoord hg, fun x hx ϑ => norm_tubeZCoord_lt_and_re_pos hg hx ϑ,
    fun x hx ϑ => norm_reflectedTubeZCoord_lt_and_re_neg hg hx ϑ, ?_⟩
  intro x hx ϑ
  obtain ⟨hx0, hx1, -, hx4, hxm1, -⟩ := norm_bounds_of_mem_midAnnularRegion hx
  obtain ⟨hchi, hchi'⟩ := cutoffNearOne_eq_zero_of_mem_midAnnularRegion hg hx
  obtain ⟨-, -, hq0, hq1, -⟩ := bounds_of_isAdmissible hg
  have hN := norm_normalizedTubeCoord hx0 ϑ
  have hN0 : normalizedTubeCoord x ϑ ≠ 0 := by intro h; rw [h, norm_zero] at hN; norm_num at hN
  have hcx : conj x ≠ 0 := (map_ne_zero _).2 hx0
  have hx4' : ‖conj x‖ ≤ 4 := by rwa [Complex.norm_conj]
  set p : ComplexTwoSpace := (normalizedTubeCoord x ϑ, x) with hp
  have hu : coordChange (x, -1 + x + tubeZCoord g (x, ϑ)) = g.normalizedTubeChart .horizontal p := by
    show _ = horizontalTubeChart g.params (normalizedTubeCoord x ϑ * (g.expNegDepth : ℂ), x)
    rw [horizontalTubeChart_of_cutoffNearOne_eq_zero _ _ _ hchi]
    simp only [coordChange, tubeZCoord]
    congr 1
    rw [show -1 + x + horizontalZCoord g.params (normalizedTubeCoord x ϑ * (g.expNegDepth : ℂ), x) - 1 - x =
      -(2 - horizontalZCoord g.params (normalizedTubeCoord x ϑ * (g.expNegDepth : ℂ), x)) by ring, div_neg, neg_div, neg_neg]
  have hν : ‖-(conj (normalizedTubeCoord x ϑ))⁻¹ * (g.expNegDepth : ℂ)‖ ≤ g.expNegDepth := by
    rw [inv_conj_eq_self_of_norm_eq_one hN, norm_mul, norm_neg, hN, Complex.norm_real,
      Real.norm_of_nonneg hq0.le, one_mul]
  have hν0 : -(conj (normalizedTubeCoord x ϑ))⁻¹ * (g.expNegDepth : ℂ) ≠ 0 := by
    rw [inv_conj_eq_self_of_norm_eq_one hN]
    exact mul_ne_zero (neg_ne_zero.2 hN0) (ofReal_ne_zero.2 hq0.ne')
  set z' := horizontalZCoord g.params (-(conj (normalizedTubeCoord x ϑ))⁻¹ * (g.expNegDepth : ℂ), conj x) with hz'
  have hzn : ‖z'‖ ≤ 16 * g.expNegDepth := norm_horizontalZCoord_le g.params hν hq1 hx4'
  have hz : z' ≠ 0 := by
    rw [hz']
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hcx) hν0) (two_sub_mul_horizontalCoefficient_ne_zero g.params hν hq1 hx4')
  have hz2 : 2 - z' ≠ 0 := by
    intro h
    have e : z' = 2 := by linear_combination -h
    rw [e] at hzn; norm_num at hzn; linarith
  have hz3 : 2 - z' - 2 * conj x ≠ 0 := by
    intro h
    have e : conj x - 1 = -(z' / 2) := by linear_combination -h / 2
    have h1 := congrArg norm e
    rw [norm_conj_sub_one, norm_neg, norm_div, Complex.norm_ofNat] at h1
    linarith
  have hu' : coordChange (-1 / conj x, 1 + -1 / conj x + reflectedTubeZCoord g (x, ϑ)) = g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) := by
    show _ = negInversionSymmetry (horizontalTubeChart g.params (-(conj (normalizedTubeCoord x ϑ))⁻¹ * (g.expNegDepth : ℂ), conj x))
    rw [horizontalTubeChart_of_cutoffNearOne_eq_zero _ _ _ hchi', negInversionSymmetry_eq_coordChange _ _ hcx hz hz2 hz3]
    rfl
  have hlr : g.scaledLogNorm p.1 = 0 := by simp [hp, GluingData.scaledLogNorm, logNorm, hN]
  have hlo := cutLevel_lt_neighborOffset_of_mem_midAnnularRegion hg hx
  obtain ⟨hdom, hPc⟩ := ((((Fact.out : TubeCoordMembership) g hg .horizontal p hN0 hx0 hx1).2.1 hN).2
    (fun j => (hlo j).le))
  have hY := ((Fact.out : OffFixedPieceCharacterization) g hg C X M).1 _ hPc.1
    (truncLogRadius_pos hg p hdom hlr hlo .horizontalNeg (Or.inl rfl)) (truncLogRadius_pos hg p hdom hlr hlo .horizontalDeck (Or.inr rfl))
  refine ⟨⟨p, hdom, hN, ?_, hu, hu'⟩, ?_⟩
  · rw [hu]; exact ⟨hPc, hY.2⟩
  · simp only [coordChange]
    rw [arg_neg_neg_one_div_conj_div_eq_zero hx0, add_zero]

instance instFactMidHorizontalPairs
    [Fact BasicCutoffProperties] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] :
    Fact MidHorizontalPairs := ⟨midHorizontalPairs_holds⟩

end MonopoleEquations.BubbleGluing
