import MonopoleEquations.QuotientGluingModel.InvolutionGluingRelations
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace InvolutionFixedPoints

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem isEtaleEquivalence_relAfterWalls [Fact EtalePreservedByFolding] [Fact TopologicalPropertiesHold] [Fact PairGluingIsFolding] (hg : g.IsAdmissible) : IsEtaleEquivalence g.pieceDomain g.RelAfterWalls :=
  (Fact.out : EtalePreservedByFolding).2 LabeledPiece g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff
    ((Fact.out : EtalePreservedByFolding).1 LabeledPiece g.pieceDomain ((Fact.out : TopologicalPropertiesHold) g hg).isOpen_pieceDomain) ((Fact.out : PairGluingIsFolding) g hg)

theorem exists_foldGluing_of_relAfterSectors_middle_bnot (hg : g.IsAdmissible) (β : Bool) (u : ComplexTwoSpace)
    (h : g.RelAfterSectors ((.middle, β), u) ((.middle, !β), u)) :
    ∃ a' b', g.RelAfterWalls ((.middle, β), u) a' ∧ g.FoldGluing a' b' ∧ g.RelAfterWalls b' ((.middle, !β), u) := by
  rcases relAfterFolds_of_relAfterSectors_of_eq_middle h rfl rfl with h | h
  · exact absurd h (not_relAfterWalls_middle_bnot hg β u)
  · exact h

theorem relAfterWalls_bnot_of_foldGluing_of_relAfterSectors [Fact EtalePreservedByFolding] [Fact TopologicalPropertiesHold] [Fact PairGluingIsFolding] [Fact FoldGluingRespectsRelAfterWalls] (hg : g.IsAdmissible) (β : Bool)
    (u : ComplexTwoSpace) (b0 : LabeledPiece × ComplexTwoSpace) (h : g.RelAfterSectors ((.middle, β), u) ((.middle, !β), u)) (hb0 : g.FoldGluing ((.middle, β), u) b0) :
    g.RelAfterWalls b0 ((.middle, !β), u) := by
  obtain ⟨a', b', h1, h2, h3⟩ := exists_foldGluing_of_relAfterSectors_middle_bnot hg β u h
  exact (isEtaleEquivalence_relAfterWalls hg).trans _ _ _ ((Fact.out : FoldGluingRespectsRelAfterWalls) g hg _ _ _ _ hb0 h2 h1) h3

theorem foldCutoff_eq_zero_of_relAfterSectors_middle_bnot [Fact FoldGluingIsFolding] (hg : g.IsAdmissible) (β : Bool) (u : ComplexTwoSpace)
    (h : g.RelAfterSectors ((.middle, β), u) ((.middle, !β), u)) : g.foldCutoff ((.middle, β), u) = 0 := by
  obtain ⟨a', b', h1, h2, h3⟩ := exists_foldGluing_of_relAfterSectors_middle_bnot hg β u h
  have F := (Fact.out : FoldGluingIsFolding) g hg
  have e1 := F.height_eq_of_rel _ _ h1
  have e2 := (F.mem_height_of_fold _ _ h2).2.2.2
  have e3 := F.height_eq_of_rel _ _ h3
  have e4 : g.foldCutoff ((.middle, β), u) = g.foldCutoff ((.middle, !β), u) := by simp [GluingData.foldCutoff]
  linarith

theorem closedPieceMap_eq_pieceMap_of_mem_middleDomain (M : QuotientModel g C X) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) : M.closedPieceMap u = M.pieceMap (.middle, true) u := by
  simp [QuotientModel.closedPieceMap, hu]

theorem involution_closedPieceMap_eq_iff_relAfterSectors (M : QuotientModel g C X) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) :
    M.tubularInvolution.involution (M.closedPieceMap u) = M.closedPieceMap u ↔ g.RelAfterSectors ((.middle, true), u) ((.middle, false), u) := by
  rw [closedPieceMap_eq_pieceMap_of_mem_middleDomain M hu, M.involution_pieceMap (.middle, true) u hu]
  show M.pieceMap (.middle, false) u = M.pieceMap (.middle, true) u ↔ _
  rw [M.isQuotientPresentation.eq_iff_rel (.middle, false) (.middle, true) u hu u hu]
  exact ⟨M.isEtaleEquivalence.symm _ _, M.isEtaleEquivalence.symm _ _⟩

theorem relAfterSectors_of_foldGluing {a b : LabeledPiece × ComplexTwoSpace} (ha : a.2 ∈ g.pieceDomain a.1) (hb : b.2 ∈ g.pieceDomain b.1) (h : g.FoldGluing a b) :
    g.RelAfterSectors a b :=
  Or.inl (Or.inr ⟨a, b, Or.inl ⟨ha, rfl⟩, h, Or.inl ⟨hb, rfl⟩⟩)

theorem pieceDomain_eq_endDomain_of_ne_middle {i : LabeledPiece} (h : i.1 ≠ .middle) : g.pieceDomain i = g.endDomain := by
  rcases i with ⟨_ | _ | _, _⟩
  · exact absurd rfl h
  · rfl
  · rfl

theorem involution_pieceMap_ne_of_ne_middle (M : QuotientModel g C X) (i : LabeledPiece) (hi : i.1 ≠ .middle) {κ : ComplexTwoSpace} (hκ : κ ∈ g.endDomain) :
    M.tubularInvolution.involution (M.pieceMap i κ) ≠ M.pieceMap i κ := by
  have hU : κ ∈ g.pieceDomain i := by rw [pieceDomain_eq_endDomain_of_ne_middle hi]; exact hκ
  have hU' : κ ∈ g.pieceDomain (swapLabel i) := by rw [pieceDomain_eq_endDomain_of_ne_middle (i := swapLabel i) hi]; exact hκ
  rw [M.involution_pieceMap i κ hU]
  intro e
  have h := (M.isQuotientPresentation.eq_iff_rel (swapLabel i) i κ hU' κ hU).1 e
  have := congrArg (fun x : LabeledPiece × ComplexTwoSpace => x.1.2) (eq_of_relAfterSectors_of_ne_middle h hi hi)
  simp [swapLabel] at this

theorem mem_offFixedPiece_of_inSector [Fact ClosedPieceMapCompatible] (hg : g.IsAdmissible) [ClosedFourManifold X] (M : QuotientModel g C X)
    {u : ComplexTwoSpace} (hu : u ∈ g.setOfLogRadiusGe 0) {i : Fin 6} {κ : ComplexTwoSpace} (h : g.InSector i u κ) (h40 : g.scaledLogNormRadius κ < 40) :
    u ∈ M.offFixedPiece := by
  obtain ⟨hKd, hm⟩ := ((Fact.out : ClosedPieceMapCompatible) g hg C X M).2.2.2 i u hu κ h h40
  refine ⟨hu, ?_⟩
  rw [hm]
  exact involution_pieceMap_ne_of_ne_middle M _ (sectors_endPiece_ne_middle i) hKd

theorem truncLogRadius_nonneg {u : ComplexTwoSpace} (hu : u ∈ g.setOfLogRadiusGe 0) (D : TubeFace) : 0 ≤ g.truncLogRadius D 1 u := by
  unfold GluingData.truncLogRadius
  split_ifs with hh
  · exact le_min (hu.2 D _ hh.choose_spec.1 hh.choose_spec.2) zero_le_one
  · exact zero_le_one

theorem exists_scaledLogNorm_eq_zero_of_truncLogRadius_eq_zero {u : ComplexTwoSpace} {D : TubeFace} (h : g.truncLogRadius D 1 u = 0) :
    ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u ∧ g.scaledLogNorm p.1 = 0 := by
  unfold GluingData.truncLogRadius at h
  split_ifs at h with hh
  · refine ⟨hh.choose, hh.choose_spec.1, hh.choose_spec.2, ?_⟩
    rcases min_cases (g.scaledLogNorm hh.choose.1) 1 with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1] at h; exact h
    · rw [h1] at h; norm_num at h
  · norm_num at h

theorem scaledLogNorm_eq_zero_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : g.scaledLogNorm z = 0 := by simp [GluingData.scaledLogNorm, logNorm, h]

theorem mem_tubeStrip_of_scaledLogNorm_lt_one [Fact MiddleDomainPropertiesHold] (hg : g.IsAdmissible) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (h1 : g.scaledLogNorm p.1 < 1)
    (hu : g.normalizedTubeChart D p ∈ g.middleDomain) : p ∈ g.tubeStrip D 1 := by
  have hS := (((Fact.out : MiddleDomainPropertiesHold) g hg).mem_middleDomain_iff_mem_tubeStrip D p (by linarith)).1 ⟨hp, hu⟩
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h1, hS.2.2.2.2.2⟩

theorem normalizedTubeChart_mem_middleDomain_of_mem_tubeStrip [Fact MiddleDomainPropertiesHold] (hg : g.IsAdmissible) {D : TubeFace} {p : ComplexTwoSpace} (hS : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (((Fact.out : MiddleDomainPropertiesHold) g hg).mem_middleDomain_iff_mem_tubeStrip D p (by linarith [hS.2.2.2.2.1])).2
    ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, by linarith [hS.2.2.2.2.1], hS.2.2.2.2.2⟩

end InvolutionFixedPoints
end MonopoleEquations.BubbleGluing
