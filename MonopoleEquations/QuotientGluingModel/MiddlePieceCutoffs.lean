import MonopoleEquations.QuotientGluingModel.PieceGluingRelations

open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations
namespace ModelCellDecomposition

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem pairGluingCutoff_middle_label_eq (b : Bool) (u : ComplexTwoSpace) : g.pairGluingCutoff ((.middle, b), u) = g.pairGluingCutoff ((.middle, true), u) := by simp [GluingData.pairGluingCutoff]
theorem foldCutoff_middle_label_eq (b : Bool) (u : ComplexTwoSpace) : g.foldCutoff ((.middle, b), u) = g.foldCutoff ((.middle, true), u) := by simp [GluingData.foldCutoff]
theorem sectorCutoff_middle_label_eq (b : Bool) (u : ComplexTwoSpace) : g.sectorCutoff ((.middle, b), u) = g.sectorCutoff ((.middle, true), u) := by simp [GluingData.sectorCutoff]

theorem middleDomain_subset_setOfLogRadiusGe : g.middleDomain ⊆ g.setOfLogRadiusGe (-50) := fun u hu =>
  ⟨hu.1, fun D p hp he => by linarith [hu.2.1 D p hp he]⟩

theorem isOpen_positiveCutoffLocus (hT : g.TopologicalProperties) (hCl : g.RelClassDescription) : IsOpen g.positiveCutoffLocus := by
  have hMt : IsOpen g.middleDomain := by simpa [GluingData.pieceDomain] using hT.isOpen_pieceDomain (.middle, true)
  have cr : ∀ D, ContinuousOn (g.truncLogRadius D 1) g.middleDomain := fun D =>
    (hT.continuousOn_truncLogRadius D 1 (by norm_num)).mono middleDomain_subset_setOfLogRadiusGe
  have c1 : ContinuousOn (fun u => g.pairGluingCutoff ((.middle, true), u)) g.middleDomain := by
    simp only [GluingData.pairGluingCutoff, if_true]
    exact ((cr .horizontal).inf (cr .horizontalNegDeck)).inf ((cr .verticalInvDeck).inf (cr .vertical))
  have c2 : ContinuousOn (fun u => g.foldCutoff ((.middle, true), u)) g.middleDomain := by
    simp only [GluingData.foldCutoff, if_true]
    exact ((cr .verticalDeck).inf (cr .verticalInv)).inf ((cr .horizontalNeg).inf (cr .horizontalDeck))
  have c3 := hCl.continuousOn_sectorCutoff true
  have : g.positiveCutoffLocus = (g.middleDomain ∩ (fun u => g.pairGluingCutoff ((.middle, true), u)) ⁻¹' Ioi 0) ∩
      ((g.middleDomain ∩ (fun u => g.foldCutoff ((.middle, true), u)) ⁻¹' Ioi 0) ∩
      (g.middleDomain ∩ (fun u => g.sectorCutoff ((.middle, true), u)) ⁻¹' Ioi 0)) := by
    ext u; simp only [GluingData.positiveCutoffLocus, mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq]; tauto
  rw [this]
  exact (c1.isOpen_inter_preimage hMt isOpen_Ioi).inter ((c2.isOpen_inter_preimage hMt isOpen_Ioi).inter
    (c3.isOpen_inter_preimage hMt isOpen_Ioi))

theorem eq_of_pieceMap_eq_of_cutoff_pos (M : QuotientModel g C X) (hCl : g.RelClassDescription) {a a' : LabeledPiece × ComplexTwoSpace} (ha : g.IsMiddlePoint a) (ha' : g.IsMiddlePoint a')
    (h1 : 0 < g.pairGluingCutoff a) (h1' : 0 < g.pairGluingCutoff a') (h2 : 0 < g.foldCutoff a) (h2' : 0 < g.foldCutoff a')
    (he : M.pieceMap a.1 a.2 = M.pieceMap a'.1 a'.2) : a = a' := by
  have hR3 := (pieceMap_eq_iff_relAfterSectors M (by rw [pieceDomain_eq_middleDomain_of_eq_middle ha.1]; exact ha.2) (by rw [pieceDomain_eq_middleDomain_of_eq_middle ha'.1]; exact ha'.2)).1 he
  have hR2 := (hCl.relAfterSectors_iff_relAfterFolds a a' ha ha').1 hR3
  exact hCl.eq_of_relAfterWalls_of_pairGluingCutoff_pos a a' (hCl.relAfterWalls_of_relAfterFolds_of_foldCutoff_pos a a' hR2 h2 h2') h1 h1'

theorem foldPairImageRankSumDouble [Fact AdmissibleRelClassDescription] [Fact TopologicalPropertiesHold] [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] : FoldPairImageRankSumDouble := by
  intro g hg C X _ _ _ M hYd
  have hCl := (Fact.out : AdmissibleRelClassDescription) g hg
  have hT := (Fact.out : TopologicalPropertiesHold) g hg
  have hB : AlternatingRankSumBasicProperties := Fact.out
  have hMV : AlternatingRankSumOpenUnionFormula := Fact.out
  have hP := isOpen_positiveCutoffLocus hT hCl
  have loc : ∀ b : Bool, ∀ u ∈ g.positiveCutoffLocus, IsLocalDiffeomorphAt modelComplexTwoSpace (𝓡 4) ∞ (M.pieceMap (.middle, b)) u :=
    fun b u hu => M.isQuotientPresentation.isLocalDiffeomorphAt (.middle, b) u hu.1
  have inj : ∀ b b' : Bool, ∀ u ∈ g.positiveCutoffLocus, ∀ u' ∈ g.positiveCutoffLocus, M.pieceMap (.middle, b) u = M.pieceMap (.middle, b') u' →
      (((.middle, b), u) : LabeledPiece × ComplexTwoSpace) = ((.middle, b'), u') := by
    intro b b' u hu u' hu' he
    exact eq_of_pieceMap_eq_of_cutoff_pos M hCl ⟨rfl, hu.1⟩ ⟨rfl, hu'.1⟩ (by rw [pairGluingCutoff_middle_label_eq]; exact hu.2.1) (by rw [pairGluingCutoff_middle_label_eq]; exact hu'.2.1)
      (by rw [foldCutoff_middle_label_eq]; exact hu.2.2.1) (by rw [foldCutoff_middle_label_eq]; exact hu'.2.2.1) he
  have emb : ∀ b : Bool, Topology.IsOpenEmbedding (fun p : ↥g.positiveCutoffLocus => M.pieceMap (.middle, b) p.1) :=
    fun b => isOpenEmbedding_restrict_of_injOn hP (loc b) (fun u hu v hv he => congrArg Prod.snd (inj b b u hu v hv he))
  set U1 := M.pieceMap (.middle, true) '' g.positiveCutoffLocus with hU1
  set U2 := M.pieceMap (.middle, false) '' g.positiveCutoffLocus with hU2
  have o1 : IsOpen U1 := isOpen_image_of_isLocalDiffeomorphAt (loc true) hP subset_rfl
  have o2 : IsOpen U2 := isOpen_image_of_isLocalDiffeomorphAt (loc false) hP subset_rfl
  have hdis : U1 ∩ U2 = ∅ := by
    ext x
    simp only [hU1, hU2, mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    have := inj false true v hv u hu he
    simp at this
  have hYdE : M.foldPairCutoffPosImage = U1 ∪ U2 := by
    ext x; constructor
    · rintro ⟨⟨⟨p, b⟩, u⟩, ⟨hp, hu⟩, h3, ⟨h2, h1⟩, rfl⟩
      simp only at hp hu; subst hp
      have hP' : u ∈ g.positiveCutoffLocus := ⟨hu, by rwa [pairGluingCutoff_middle_label_eq] at h1, by rwa [foldCutoff_middle_label_eq] at h2, by rwa [sectorCutoff_middle_label_eq] at h3⟩
      cases b
      · exact Or.inr ⟨u, hP', rfl⟩
      · exact Or.inl ⟨u, hP', rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨((.middle, true), u), ⟨rfl, hu.1⟩, hu.2.2.2, ⟨hu.2.2.1, hu.2.1⟩, rfl⟩
      · exact ⟨((.middle, false), u), ⟨rfl, hu.1⟩, by rw [sectorCutoff_middle_label_eq]; exact hu.2.2.2,
          ⟨by rw [foldCutoff_middle_label_eq]; exact hu.2.2.1, by rw [pairGluingCutoff_middle_label_eq]; exact hu.2.1⟩, rfl⟩
  have hE : HasAlternatingRankSum ↥(U1 ∩ U2) 0 := by rw [hdis]; exact hB.2.2.2.2.2 _
  rw [hYdE] at hYd ⊢
  have mv := hMV X U1 U2 o1 o2
  obtain ⟨f1, -⟩ := mv.2.1 hYd (hasFiniteHomology_of_hasAlternatingRankSum hE)
  refine ⟨hasFiniteHomology_of_homeomorph hB (homeomorphImage (emb true)).symm f1, fun c hc => ?_⟩
  have := mv.1 c c 0 (hasAlternatingRankSum_of_homeomorph hB (homeomorphImage (emb true)) hc)
    (hasAlternatingRankSum_of_homeomorph hB (homeomorphImage (emb false)) hc) hE
  rwa [show c + c - 0 = 2 * c by ring] at this

end ModelCellDecomposition
end MonopoleEquations
