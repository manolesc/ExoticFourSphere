import MonopoleEquations.QuotientGluingModel.VerticalHoleBasePointSymmetry
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.VerticalHoleBasePoint

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma neg_one_le_scaledLogNorm_of_neg_two_le (hP : g.CutoffProfileProperties) {x : ℂ} (h : -2 ≤ logNorm x) : -1 ≤ g.scaledLogNorm x := by
  obtain ⟨hL, -⟩ := parameter_bounds_of_cutoffProfileProperties hP
  unfold GluingData.scaledLogNorm GluingData.heightUnit; rw [le_div_iff₀ (by linarith)]; linarith

lemma neg_thousand_le_scaledLogNorm_of_neg_depth_le (hP : g.CutoffProfileProperties) {x : ℂ} (h : -g.depth ≤ logNorm x) : -1000 ≤ g.scaledLogNorm x := by
  obtain ⟨hL, -⟩ := parameter_bounds_of_cutoffProfileProperties hP
  unfold GluingData.scaledLogNorm GluingData.heightUnit; rw [le_div_iff₀ (by linarith)]; linarith

lemma cutLevel_le_neighborOffset_verticalBasePoint (hP : g.CutoffProfileProperties) {D : TubeFace} (hD : D = .verticalDeck ∨ D = .verticalInv) {v : ℂ} (hv : ‖v + 1‖ = 2)
    (hre : v.re ≤ holeBasePointRe g.expNegDepth) : ∀ j, cutLevel D j ≤ g.neighborOffset D j (verticalBasePoint v) := by
  obtain ⟨hL, hc0, hc1, he0, he1, hq0, hq1, hlq, hr0⟩ := parameter_bounds_of_cutoffProfileProperties hP
  have hv1 : v ≠ 1 := ne_one_of_re_le_of_lt_one hre (holeBasePointRe_lt_one hq0)
  obtain ⟨b0, b2⟩ := le_norm_transitionAtZero_and_localCoordAtOne hv hv1
  have a0 := neg_one_le_scaledLogNorm_of_neg_two_le hP (neg_two_le_logNorm_of_le_norm b0)
  have a2 := neg_one_le_scaledLogNorm_of_neg_two_le hP (neg_two_le_logNorm_of_le_norm b2)
  have a1 : -1000 ≤ g.scaledLogNorm (transitionAtInfinity (verticalBasePoint v)) := by
    apply neg_thousand_le_scaledLogNorm_of_neg_depth_le hP
    rw [(transition_values_verticalBasePoint hv hv1).2.1, ← hlq]
    exact log_le_logNorm_of_re_le hv hq0 hq1 hre
  rcases hD with rfl | rfl <;> intro j <;> fin_cases j <;> simp [cutLevel, GluingData.neighborOffset] <;> linarith

lemma verticalBasePoint_mem_domain_and_middlePiece (hP : g.CutoffProfileProperties) (hg : g.IsAdmissible) (hMem : TubeCoordMembership) {D : TubeFace} (hD : D = .verticalDeck ∨ D = .verticalInv) {N : ℂ}
    (hN : ‖N‖ = 1) {v : ℂ} (hv : ‖v + 1‖ = 2) (hre : v.re ≤ holeBasePointRe g.expNegDepth) :
    (N, verticalBasePoint v) ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D (N, verticalBasePoint v) ∈ g.middlePieceAwayFromCorners := by
  obtain ⟨-, -, -, -, -, hq0, -⟩ := parameter_bounds_of_cutoffProfileProperties hP
  have hv1 : v ≠ 1 := ne_one_of_re_le_of_lt_one hre (holeBasePointRe_lt_one hq0)
  have hN0 : N ≠ 0 := by intro h; rw [h, norm_zero] at hN; norm_num at hN
  exact ((hMem g hg D (N, verticalBasePoint v) hN0 (verticalBasePoint_ne_zero_and_ne_one hv hv1).1 (verticalBasePoint_ne_zero_and_ne_one hv hv1).2).2.1 hN).2 (cutLevel_le_neighborOffset_verticalBasePoint hP hD hv hre)

lemma truncLogRadius_pos_of_forall_scaledLogNorm_pos {D : TubeFace} {u : ComplexTwoSpace} (H : ∀ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u → 0 < g.scaledLogNorm p.1) :
    0 < g.truncLogRadius D 1 u := by
  unfold GluingData.truncLogRadius
  split_ifs with h
  · exact lt_min (H _ h.choose_spec.1 h.choose_spec.2) one_pos
  · exact one_pos

lemma normalizedTubeChart_mem_offFixedPieceAwayFromCorners (hP : g.CutoffProfileProperties) (hg : g.IsAdmissible) (hMem : TubeCoordMembership) (hNb : g.TubeNeighborProperties) (M : QuotientModel g C X)
    (hoff : ∀ u ∈ g.setOfLogRadiusGe 0, 0 < g.truncLogRadius .horizontalNeg 1 u → 0 < g.truncLogRadius .horizontalDeck 1 u → u ∈ M.offFixedPiece)
    {D : TubeFace} (hD : D = .verticalDeck ∨ D = .verticalInv) {N : ℂ} (hN : ‖N‖ = 1) {v : ℂ} (hv : ‖v + 1‖ = 2)
    (hre : v.re ≤ holeBasePointRe g.expNegDepth) : g.normalizedTubeChart D (N, verticalBasePoint v) ∈ M.offFixedPieceAwayFromCorners := by
  obtain ⟨hdom, hPc⟩ := verticalBasePoint_mem_domain_and_middlePiece hP hg hMem hD hN hv hre
  have hlr : g.scaledLogNorm N = 0 := by simp [GluingData.scaledLogNorm, logNorm, hN]
  have h0 := cutLevel_le_neighborOffset_verticalBasePoint hP hD hv hre 0
  refine ⟨hPc, (hoff _ hPc.1 (truncLogRadius_pos_of_forall_scaledLogNorm_pos ?_) (truncLogRadius_pos_of_forall_scaledLogNorm_pos ?_)).2⟩
  · intro p hp heq
    obtain ⟨j, hj, hl, -⟩ := hNb.neighbor_of_normalizedTubeChart_eq D .horizontalNeg (by rcases hD with rfl | rfl <;> decide) (N, verticalBasePoint v) hdom p hp
      heq.symm
    rcases hD with rfl | rfl <;> fin_cases j <;> simp [neighbor] at hj
    rw [hl]; simp [neighborLogRadius, hlr, cutLevel] at h0 ⊢; linarith
  · intro p hp heq
    obtain ⟨j, hj, -⟩ := hNb.neighbor_of_normalizedTubeChart_eq D .horizontalDeck (by rcases hD with rfl | rfl <;> decide) (N, verticalBasePoint v) hdom p hp
      heq.symm
    rcases hD with rfl | rfl <;> fin_cases j <;> simp [neighbor] at hj

lemma verticalDeckFoldedPair_tubeNearZeroNegOne (hP : g.CutoffProfileProperties) (hg : g.IsAdmissible) (hMem : TubeCoordMembership) (hNb : g.TubeNeighborProperties) (M : QuotientModel g C X)
    (hoff : ∀ u ∈ g.setOfLogRadiusGe 0, 0 < g.truncLogRadius .horizontalNeg 1 u → 0 < g.truncLogRadius .horizontalDeck 1 u → u ∈ M.offFixedPiece)
    {v : ℂ} (hv : ‖v + 1‖ = 2) (hre : v.re ≤ holeBasePointRe g.expNegDepth) (ϑ : Circle) :
    M.VerticalDeckFoldedPair (tubeNearZeroNegOne (expNegHalfDepth g) v ϑ) (tubeNearZeroNegOne (expNegHalfDepth g) v (-ϑ)) π := by
  obtain ⟨-, -, -, -, -, hq0, -⟩ := parameter_bounds_of_cutoffProfileProperties hP
  have hv1 : v ≠ 1 := ne_one_of_re_le_of_lt_one hre (holeBasePointRe_lt_one hq0)
  refine ⟨⟨((ϑ : ℂ), verticalBasePoint v), (verticalBasePoint_mem_domain_and_middlePiece hP hg hMem (Or.inl rfl) (Circle.norm_coe ϑ) hv hre).1,
    Circle.norm_coe ϑ, ?_, (normalizedTubeChart_verticalDeck_verticalBasePoint hP hv hv1 ϑ).symm, ?_⟩, rfl⟩
  · rw [← normalizedTubeChart_verticalDeck_verticalBasePoint hP hv hv1 ϑ]
    exact normalizedTubeChart_mem_offFixedPieceAwayFromCorners hP hg hMem hNb M hoff (Or.inl rfl) (Circle.norm_coe ϑ) hv hre
  · rw [← normalizedTubeChart_verticalDeck_verticalBasePoint hP hv hv1 (-ϑ)]
    congr 1
    simp only [verticalFoldingMap, Prod.mk.injEq]
    refine ⟨?_, (one_sub_conj_verticalBasePoint hv hv1).symm⟩
    rw [conj_circle_eq_inv, inv_inv, Circle.coe_neg]

lemma verticalInvFoldedPair_tubeAtInfinityAdd (hP : g.CutoffProfileProperties) (hg : g.IsAdmissible) (hMem : TubeCoordMembership) (hNb : g.TubeNeighborProperties) (M : QuotientModel g C X)
    (hoff : ∀ u ∈ g.setOfLogRadiusGe 0, 0 < g.truncLogRadius .horizontalNeg 1 u → 0 < g.truncLogRadius .horizontalDeck 1 u → u ∈ M.offFixedPiece)
    {v : ℂ} (hv : ‖v + 1‖ = 2) (hre : v.re ≤ holeBasePointRe g.expNegDepth) (ϑ : Circle) :
    M.VerticalInvFoldedPair (tubeAtInfinityAdd (expNegHalfDepth g) v ϑ) (tubeAtInfinityAdd (expNegHalfDepth g) v (-ϑ)) π := by
  obtain ⟨-, -, -, -, -, hq0, -⟩ := parameter_bounds_of_cutoffProfileProperties hP
  have hv1 : v ≠ 1 := ne_one_of_re_le_of_lt_one hre (holeBasePointRe_lt_one hq0)
  have hn1 : ‖-(ϑ : ℂ)⁻¹‖ = 1 := by rw [norm_neg, norm_inv, Circle.norm_coe, inv_one]
  refine ⟨⟨(-(ϑ : ℂ)⁻¹, verticalBasePoint v), (verticalBasePoint_mem_domain_and_middlePiece hP hg hMem (Or.inr rfl) hn1 hv hre).1,
    hn1, ?_, (normalizedTubeChart_verticalInv_verticalBasePoint hP hv hv1 ϑ).symm, ?_⟩, rfl⟩
  · rw [← normalizedTubeChart_verticalInv_verticalBasePoint hP hv hv1 ϑ]
    exact normalizedTubeChart_mem_offFixedPieceAwayFromCorners hP hg hMem hNb M hoff (Or.inr rfl) hn1 hv hre
  · rw [← normalizedTubeChart_verticalInv_verticalBasePoint hP hv hv1 (-ϑ)]
    congr 1
    simp only [verticalFoldingMap, Prod.mk.injEq]
    refine ⟨?_, (one_sub_conj_verticalBasePoint hv hv1).symm⟩
    rw [map_neg, map_inv₀, conj_circle_eq_inv, inv_inv, Circle.coe_neg]

end MonopoleEquations.VerticalHoleBasePoint
