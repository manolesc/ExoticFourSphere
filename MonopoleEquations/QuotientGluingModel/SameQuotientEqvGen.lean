import MonopoleEquations.QuotientGluingModel.HorizontalDeckFoldPartner
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.GluedPairEquivalence

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma hasFoldPartner_of_horizontalDeck (M : QuotientModel g C X) (hg : g.IsAdmissible) (hL : 0 < g.depth) (hMem : TubeCoordMembership) (hPcMt : g.middlePieceAwayFromCorners ⊆ g.middleDomain)
    (hOff : ∀ (N : ℂ) (s θ : ℝ), ‖N‖ = 1 → (N, exp (s + θ * Complex.I)) ∈ g.normalizedTubeDomain .horizontalDeck →
      g.normalizedTubeChart .horizontalDeck (N, exp (s + θ * Complex.I)) ∈ g.middlePieceAwayFromCorners →
      (g.normalizedTubeChart .horizontalDeck (N, exp (s + θ * Complex.I)) ∈ M.offFixedPiece ↔ ¬ ∃ j : ℤ, 2 * g.areaCoord s + g.twists.angularTwist θ = j))
    {u : ComplexTwoSpace} (hu : u ∈ M.offFixedPieceAwayFromCorners) {q : ComplexTwoSpace} (hq : q ∈ g.normalizedTubeDomain .horizontalDeck) (he : g.normalizedTubeChart .horizontalDeck q = u)
    (h1 : ‖q.1‖ = 1) (β : Bool) : HasFoldPartner M β u := by
  obtain ⟨N, w⟩ := q
  have h1' : ‖N‖ = 1 := h1
  have hN0 : N ≠ 0 := fun h => by rw [h, norm_zero] at h1'; exact zero_ne_one h1'
  have hw0 : w ≠ 0 := hq.1
  have hw1 : w ≠ 1 := hq.2.1
  have hrep : w = exp (↑(Real.log ‖w‖) + ↑(arg w) * I) := by
    conv_lhs => rw [← Complex.exp_log hw0]
    congr 1
  have hrep2 : w = exp (↑(Real.log ‖w‖) + ↑(arg w - 2 * π) * I) := by
    conv_lhs => rw [hrep]
    rw [show (↑(Real.log ‖w‖) : ℂ) + ↑(arg w - 2 * π) * I =
      (↑(Real.log ‖w‖) + ↑(arg w) * I) - 2 * π * I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hH := (mem_middlePieceAwayFromCorners_iff_cutLevel_le hMem hg hN0 hw0 hw1 h1').mp ⟨hq, normalizedTubeChart_mem_of_eq he hu.1⟩
  have H0 : (0 : ℝ) ≤ Real.log ‖w‖ / g.heightUnit + 500 := hH 0
  have H1 : (0 : ℝ) ≤ 500 - Real.log ‖w‖ / g.heightUnit := hH 1
  have ha : -(g.depth / 2) ≤ Real.log ‖w‖ := (div_heightUnit_bounds_iff (g := g) hL _).1.1 (by linarith)
  have hb : Real.log ‖w‖ ≤ g.depth / 2 := (div_heightUnit_bounds_iff (g := g) hL _).2.1 (by linarith)
  have hY : u ∈ M.offFixedPiece := ⟨middlePieceAwayFromCorners_subset_setOfLogRadiusGe hu.1, hu.2⟩
  have hoff : ∀ φ : ℝ, w = exp (↑(Real.log ‖w‖) + ↑φ * I) →
      2 * g.areaCoord (Real.log ‖w‖) + g.twists.angularTwist φ ≠ 0 := by
    intro φ hφ h0
    have hx := (hOff N (Real.log ‖w‖) φ h1' (by rw [← hφ]; exact hq)
      (by rw [← hφ]; exact normalizedTubeChart_mem_of_eq he hu.1)).mp (by rw [← hφ, he]; exact hY)
    exact hx ⟨0, by simp [h0]⟩
  obtain ⟨hσ1, hσ2⟩ := areaCoord_bounds (g := g) ha hb
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have ha1 := Complex.neg_pi_lt_arg w
  have ha2 := Complex.arg_le_pi w
  have g2 : g.twists.angularTwist 2 = 0 := g.twists.angularTwist_eq_zero 2 (by linarith) le_rfl
  by_cases ha' : arg w ≤ 2
  · have g0 : g.twists.angularTwist (arg w) = 0 := g.twists.angularTwist_eq_zero _ (by linarith) ha'
    exact hasFoldPartner_horizontalDeck_of_angle_lift M hg hL hMem hPcMt hu hq he h1' β _ _ hrep ha hb (by rw [g0]; linarith)
      (by rw [g0]; linarith) (hoff _ hrep) (Or.inl g0)
  have ha'' : 2 < arg w := lt_of_not_ge ha'
  have hcos : Real.cos (arg w) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hg0 : 0 ≤ g.twists.angularTwist (arg w) := by
    have := g.twists.monotone_angularTwist ha''.le; rwa [g2] at this
  have hg1 : g.twists.angularTwist (arg w) ≤ 1 := by
    have := g.twists.monotone_angularTwist (show arg w ≤ 2 + 2 * π by linarith)
    rw [g.twists.angularTwist_add_two_pi, g2] at this; linarith
  by_cases hs : g.areaCoord (Real.log ‖w‖) ≤ 1 / 2 - g.twists.angularTwist (arg w)
  · exact hasFoldPartner_horizontalDeck_of_angle_lift M hg hL hMem hPcMt hu hq he h1' β _ _ hrep ha hb hs (by linarith) (hoff _ hrep)
      (Or.inr hcos)
  · have hs' := lt_of_not_ge hs
    have hgm : g.twists.angularTwist (arg w - 2 * π) = g.twists.angularTwist (arg w) - 1 := by
      have := g.twists.angularTwist_add_two_pi (arg w - 2 * π)
      rw [sub_add_cancel] at this; linarith
    exact hasFoldPartner_horizontalDeck_of_angle_lift M hg hL hMem hPcMt hu hq he h1' β _ _ hrep2 ha hb
      (by rw [hgm]; linarith) (by rw [hgm]; linarith)
      (hoff _ hrep2) (Or.inr (by rw [Real.cos_sub_two_pi]; exact hcos))

lemma eqvGen_of_relAfterFolds (M : QuotientModel g C X) (hg : g.IsAdmissible) (hL : 0 < g.depth) (hne : ∀ D, ∀ p ∈ g.normalizedTubeDomain D, p.1 ≠ 0)
    (hMem : TubeCoordMembership) (hPcMt : g.middlePieceAwayFromCorners ⊆ g.middleDomain)
    (hOff13 : ∀ p ∈ g.normalizedTubeDomain .horizontalNeg, ‖p.1‖ = 1 → g.normalizedTubeChart .horizontalNeg p ∈ g.middlePieceAwayFromCorners → (g.normalizedTubeChart .horizontalNeg p ∈ M.offFixedPiece ↔ ‖p.2‖ ≠ 1))
    (hOff23 : ∀ (N : ℂ) (s θ : ℝ), ‖N‖ = 1 → (N, exp (s + θ * Complex.I)) ∈ g.normalizedTubeDomain .horizontalDeck →
      g.normalizedTubeChart .horizontalDeck (N, exp (s + θ * Complex.I)) ∈ g.middlePieceAwayFromCorners →
      (g.normalizedTubeChart .horizontalDeck (N, exp (s + θ * Complex.I)) ∈ M.offFixedPiece ↔ ¬ ∃ j : ℤ, 2 * g.areaCoord s + g.twists.angularTwist θ = j))
    (hEt : IsEtaleEquivalence g.pieceDomain g.RelAfterWalls) (hF : IsFoldingInvolution g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff)
    {β γ : Bool} {p p' : ComplexTwoSpace} (hp : p ∈ M.offFixedPieceAwayFromCorners) (hp' : p' ∈ M.offFixedPieceAwayFromCorners)
    (h : g.RelAfterFolds ((.middle, β), p) ((.middle, γ), p')) : Relation.EqvGen (GluedPairRel M) p p' := by
  have hr := heightUnit_pos (g := g) hL
  rcases h with h | ⟨a', b', h1, hΦ, h2⟩
  · exact eqvGen_gluedPairRel_of_relAfterWalls M hr hne h hp hp'
  have ha' := hF.height_eq_of_rel _ _ h1
  have hm := (hF.mem_height_of_fold _ _ hΦ).2.2.2
  have hb' := hF.height_eq_of_rel _ _ h2
  have n1 := foldCutoff_nonneg (g := g) (a := ((.middle, β), p)) rfl (middlePieceAwayFromCorners_subset_setOfLogRadiusGe hp.1)
  have n2 := foldCutoff_nonneg (g := g) (a := ((.middle, γ), p')) rfl (middlePieceAwayFromCorners_subset_setOfLogRadiusGe hp'.1)
  have h0 : g.foldCutoff ((.middle, β), p) = 0 := by linarith
  obtain ⟨D, hD, q, hq, he, hn⟩ := exists_fold_face_of_foldCutoff_eq_zero hr hne (a := ((.middle, β), p)) rfl (middlePieceAwayFromCorners_subset_setOfLogRadiusGe hp.1) h0
  have hP : HasFoldPartner M β p := by
    rcases hD with rfl | rfl | rfl | rfl
    · exact hasFoldPartner_verticalDeck M hg hMem hPcMt hp hq he hn (hne _ _ hq) β
    · exact hasFoldPartner_verticalInv M hg hMem hPcMt hp hq he hn (hne _ _ hq) β
    · exact hasFoldPartner_horizontalNeg M hg hMem hPcMt hOff13 hp hq he hn (hne _ _ hq) β
    · exact hasFoldPartner_of_horizontalDeck M hg hL hMem hPcMt hOff23 hp hq he hn β
  obtain ⟨u0, hu0, hΦ0, hpair⟩ := hP
  have hR : g.RelAfterWalls ((.middle, !β), u0) b' := hF.rel_of_fold_of_rel _ _ _ _ hΦ0 hΦ h1
  have hR' : g.RelAfterWalls ((.middle, !β), u0) ((.middle, γ), p') := hEt.trans _ _ _ hR h2
  have hY0 : u0 ∈ M.offFixedPieceAwayFromCorners :=
    ⟨hu0, involution_ne_of_relAfterSectors M (hPcMt hu0) (hPcMt hp'.1) _ _ (relAfterSectors_of_relAfterWalls hR') hp'.2⟩
  have e1 := eqvGen_gluedPairRel_of_relAfterWalls M hr hne hR' hY0 hp'
  rcases hpair with hr' | hr'
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hr') e1
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (hr' hY0))) e1

end MonopoleEquations.GluedPairEquivalence

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.GluedPairEquivalence

theorem sameQuotientEqvGenGluedPairs [Fact ClosedPieceMapCompatible] [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold]
    [Fact TopologicalPropertiesHold] [Fact FourManifoldQuotient.EtalePreservedByFolding] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] : SameQuotientEqvGenGluedPairs := by
  intro g hg C X _ _ _ M p hp p' hp' hQ
  have hIM := (Fact.out : ClosedPieceMapCompatible) g hg C X M
  have hOff := (Fact.out : OffFixedPieceCharacterization) g hg C X M
  have hL : 0 < g.depth := by have := ((Fact.out : ParameterBoundsHold) g hg).depth_ge; linarith
  have hne := ((Fact.out : NormalizationPropertiesHold) g hg).fst_ne_zero_of_mem_normalizedTubeDomain
  have hPcMt : g.middlePieceAwayFromCorners ⊆ g.middleDomain := hIM.2.1
  have hES := (Fact.out : FourManifoldQuotient.EtalePreservedByFolding)
  have hEt : IsEtaleEquivalence g.pieceDomain g.RelAfterWalls :=
    hES.2 _ _ _ _ _ (hES.1 _ _ ((Fact.out : TopologicalPropertiesHold) g hg).isOpen_pieceDomain) ((Fact.out : PairGluingIsFolding) g hg)
  have hpM : p ∈ g.middleDomain := hPcMt hp.1
  have hpM' : p' ∈ g.middleDomain := hPcMt hp'.1
  have key : ∀ β, g.RelAfterSectors ((.middle, β), p) ((.middle, true), p') → Relation.EqvGen (GluedPairRel M) p p' := fun β h =>
    eqvGen_of_relAfterFolds M hg hL hne (Fact.out : TubeCoordMembership) hPcMt hOff.2.2.1 hOff.2.2.2 hEt
      ((Fact.out : FoldGluingIsFolding) g hg) hp hp' (relAfterFolds_of_relAfterSectors h rfl rfl)
  rcases hQ with h | h
  · apply key true
    refine (M.isQuotientPresentation.eq_iff_rel (.middle, true) (.middle, true) p hpM p' hpM').mp ?_
    rw [← closedPieceMap_eq_pieceMap_of_mem_middleDomain M hpM, ← closedPieceMap_eq_pieceMap_of_mem_middleDomain M hpM', h]
  · apply key false
    refine (M.isQuotientPresentation.eq_iff_rel (.middle, false) (.middle, true) p hpM p' hpM').mp ?_
    rw [← closedPieceMap_eq_pieceMap_of_mem_middleDomain M hpM', h, closedPieceMap_eq_pieceMap_of_mem_middleDomain M hpM]
    have h2 := M.involution_pieceMap (.middle, true) p hpM
    simp only [swapLabel, Bool.not_true] at h2
    exact h2.symm

instance instFactSameQuotientEqvGenGluedPairs
    [Fact ClosedPieceMapCompatible] [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold]
    [Fact TopologicalPropertiesHold] [Fact FourManifoldQuotient.EtalePreservedByFolding] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] : Fact SameQuotientEqvGenGluedPairs :=
  ⟨sameQuotientEqvGenGluedPairs⟩

end MonopoleEquations.BubbleGluing
