import MonopoleEquations.QuotientGluingModel.VerticalHoleBasePointMembership
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.VerticalHoleBasePoint

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma mem_horizontalTubeDomain_of_norm_eq (hP : g.CutoffProfileProperties) {N w : ℂ} (hN : ‖N‖ = 1) (hw : ‖w‖ = expNegHalfDepth g) :
    (N * g.expNegDepth, w) ∈ horizontalTubeDomain g.params := by
  obtain ⟨hL, hc0, hc1, he0, he1, hq0, hq1, -⟩ := parameter_bounds_of_cutoffProfileProperties hP
  have hdel := hP.tubeRadius_bounds.2.2.2
  have hN0 : N ≠ 0 := by intro h; rw [h, norm_zero] at hN; norm_num at hN
  refine ⟨mul_ne_zero hN0 (by exact_mod_cast hq0.ne'), ?_, ?_, ?_⟩
  · rw [norm_mul, hN, Complex.norm_real, Real.norm_of_nonneg hq0.le, one_mul,
      max_eq_left (by rw [hw]; linarith), mul_one]
    refine lt_of_le_of_lt ?_ hdel
    unfold GluingData.expNegDepth; exact Real.exp_le_exp.mpr (by linarith)
  · intro h; simp only at h; rw [h, norm_zero] at hw; linarith
  · intro h; simp only at h; rw [h, norm_one] at hw; linarith

lemma horizontalGluedPair_holeBasePoint (hP : g.CutoffProfileProperties) (hg : g.IsAdmissible) (hMem : TubeCoordMembership) (hNb : g.TubeNeighborProperties) (M : QuotientModel g C X)
    (hoff : ∀ u ∈ g.setOfLogRadiusGe 0, 0 < g.truncLogRadius .horizontalNeg 1 u → 0 < g.truncLogRadius .horizontalDeck 1 u → u ∈ M.offFixedPiece) (ϑ : Circle) :
    M.HorizontalGluedPair (tubeNearZeroNegOne (expNegHalfDepth g) (holeBasePoint g.expNegDepth) ϑ) (tubeAtInfinityAdd (expNegHalfDepth g) (conj (holeBasePoint g.expNegDepth)) (-ϑ)) π := by
  obtain ⟨hL, hc0, hc1, he0, he1, hq0, hq1, -⟩ := parameter_bounds_of_cutoffProfileProperties hP
  obtain ⟨hn, hn'⟩ := norm_holeBasePoint_add_one_and_conj g.expNegDepth
  have hre : (holeBasePoint g.expNegDepth).re ≤ holeBasePointRe g.expNegDepth := le_of_eq rfl
  have hre' : (conj (holeBasePoint g.expNegDepth)).re ≤ holeBasePointRe g.expNegDepth := by rw [conj_re]; exact hre
  have hv1 := ne_one_of_re_le_of_lt_one hre (holeBasePointRe_lt_one hq0)
  have hv1' := ne_one_of_re_le_of_lt_one hre' (holeBasePointRe_lt_one hq0)
  have hϑ : (ϑ : ℂ) ≠ 0 := Circle.coe_ne_zero ϑ
  have hϑn := Circle.norm_coe ϑ
  have he : (expNegHalfDepth g : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  have hen : ‖(expNegHalfDepth g : ℂ) * ϑ‖ = expNegHalfDepth g := by
    rw [norm_mul, hϑn, Complex.norm_real, Real.norm_of_nonneg he0.le, mul_one]
  have hen' : ‖conj ((expNegHalfDepth g : ℂ) * ϑ)‖ = expNegHalfDepth g := by rw [Complex.norm_conj, hen]
  set p : ComplexTwoSpace := (I, (expNegHalfDepth g : ℂ) * ϑ) with hpdef
  have hn14 : g.fromNormalized .horizontal p = (I * g.expNegDepth, (expNegHalfDepth g : ℂ) * ϑ) := by simp [GluingData.fromNormalized, hpdef]
  have hmW : g.fromNormalized .horizontalNegDeck (horizontalGluingMap p) = (-I * g.expNegDepth, conj ((expNegHalfDepth g : ℂ) * ϑ)) := by
    simp [GluingData.fromNormalized, horizontalGluingMap, hpdef]
  have hd14 : g.fromNormalized .horizontal p ∈ tubeDomain g.params .horizontal := by rw [hn14]; exact mem_horizontalTubeDomain_of_norm_eq hP norm_I hen
  have hd24 : g.fromNormalized .horizontalNegDeck (horizontalGluingMap p) ∈ tubeDomain g.params .horizontalNegDeck := by
    rw [hmW]; exact mem_horizontalTubeDomain_of_norm_eq hP (by rw [norm_neg, norm_I]) hen'
  have hp2 : (expNegHalfDepth g : ℂ) * ϑ ≠ 0 := mul_ne_zero he hϑ
  have hp3 : (expNegHalfDepth g : ℂ) * ϑ ≠ 1 := by
    intro h; have := congrArg norm h; rw [hen, norm_one] at this; linarith
  have hp : p ∈ g.normalizedTubeDomain .horizontal := ⟨hp2, hp3, hd14⟩
  obtain ⟨hdom25, -⟩ := verticalBasePoint_mem_domain_and_middlePiece hP hg hMem (Or.inl rfl) hϑn hn hre
  have hn35 : ‖-(((-ϑ : Circle) : ℂ))⁻¹‖ = 1 := by rw [norm_neg, norm_inv, Circle.norm_coe, inv_one]
  obtain ⟨hdom35, -⟩ := verticalBasePoint_mem_domain_and_middlePiece hP hg hMem (Or.inr rfl) hn35 hn' hre'
  have hCor := hg.1.tubeOverlapsAtCorners
  have e1 : g.normalizedTubeChart .verticalDeck ((ϑ : ℂ), verticalBasePoint (holeBasePoint g.expNegDepth)) = g.normalizedTubeChart .horizontal p := by
    refine (hCor .verticalDeck .horizontal (by decide) _ hdom25.2.2 _ hd14).mpr (Or.inr ?_)
    rw [hn14, (fromNormalized_vertical_verticalBasePoint hn hv1 _).1]
    refine ⟨?_, by simp [mul_comm]⟩
    rw [(transition_values_verticalBasePoint hn hv1).2.1, two_mul_holeBasePoint_sub_one_div_eq]
  have e2 : g.normalizedTubeChart .verticalInv (-(((-ϑ : Circle) : ℂ))⁻¹, verticalBasePoint (conj (holeBasePoint g.expNegDepth))) = g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) := by
    refine (hCor .verticalInv .horizontalNegDeck (by decide) _ hdom35.2.2 _ hd24).mpr (Or.inr ?_)
    rw [hmW, (fromNormalized_vertical_verticalBasePoint hn' hv1' _).2]
    refine ⟨?_, ?_⟩
    · rw [(transition_values_verticalBasePoint hn' hv1').2.1, two_mul_conj_holeBasePoint_sub_one_div_eq]
    · simp only [map_mul, conj_ofReal, conj_circle_eq_inv, Circle.coe_neg, neg_inv, neg_neg]; ring
  refine ⟨⟨p, hp, norm_I, ?_, ?_, ?_⟩, ?_⟩
  · rw [← normalizedTubeChart_verticalDeck_verticalBasePoint hP hn hv1 ϑ]
    exact normalizedTubeChart_mem_offFixedPieceAwayFromCorners hP hg hMem hNb M hoff (Or.inl rfl) hϑn hn hre
  · rw [← normalizedTubeChart_verticalDeck_verticalBasePoint hP hn hv1 ϑ, e1]
  · rw [← normalizedTubeChart_verticalInv_verticalBasePoint hP hn' hv1' (-ϑ), e2]
  · have harg : -(tubeAtInfinityAdd (expNegHalfDepth g) (conj (holeBasePoint g.expNegDepth)) (-ϑ)).1 / (tubeNearZeroNegOne (expNegHalfDepth g) (holeBasePoint g.expNegDepth) ϑ).1 =
        ((1 / expNegHalfDepth g ^ 2 : ℝ) : ℂ) := by
      simp only [tubeAtInfinityAdd, tubeNearZeroNegOne, coordChange, Circle.coe_neg]
      push_cast
      field_simp
    rw [harg, arg_ofReal_of_nonneg (by positivity), add_zero]

end MonopoleEquations.VerticalHoleBasePoint
