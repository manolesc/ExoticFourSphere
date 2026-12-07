import MonopoleEquations.QuotientGluingModel.VerticalPairChartLemmas
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.VerticalPairFamilies
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def circleProdEmb (q : Circle × ℂ) : ComplexTwoSpace := ((q.1 : ℂ), q.2)

lemma continuous_circleProdEmb : Continuous circleProdEmb :=
  (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

lemma norm_circleProdEmb_fst (q : Circle × ℂ) : ‖(circleProdEmb q).1‖ = 1 := norm_coe_circle _

lemma circleProdEmb_fst_ne_zero (q : Circle × ℂ) : (circleProdEmb q).1 ≠ 0 := Circle.coe_ne_zero _

def familyParams (M : QuotientModel g C X) (D : TubeFace) : Set (Circle × ℂ) :=
  {q | q.2 ≠ 0 ∧ q.2 ≠ 1 ∧ circleProdEmb q ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D (circleProdEmb q) ∈ M.offFixedPieceAwayFromCorners}

lemma ne_horizontalNeg_of_isVertical {D : TubeFace} (hD : IsVertical D) : D ≠ .horizontalNeg := by
  rcases hD with rfl | rfl | rfl | rfl <;> decide
lemma ne_horizontalDeck_of_isVertical {D : TubeFace} (hD : IsVertical D) : D ≠ .horizontalDeck := by
  rcases hD with rfl | rfl | rfl | rfl <;> decide

lemma truncLogRadius_normalizedTubeChart_pos (hA : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hD : IsVertical D) (hne : D ≠ D') {p : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain D) (hlr : g.scaledLogNorm p.1 = 0) (her : ∀ j, 0 < g.neighborOffset D j p.2) :
    0 < g.truncLogRadius D' 1 (g.normalizedTubeChart D p) := by
  by_cases hT : g.normalizedTubeChart D p ∈ tube g.params D'
  · rw [← hA.image_normalizedTubeChart D'] at hT
    obtain ⟨p', hp', he⟩ := hT
    rw [← he, hA.truncLogRadius_normalizedTubeChart D' 1 p' hp']
    obtain ⟨j, -, hj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' hne p hp p' hp' he.symm
    rw [hj, hlr]; exact lt_min (neighborLogRadius_zero_pos hD j (her j)) one_pos
  · rw [hA.truncLogRadius_of_not_mem_tube D' 1 _ hT]; exact one_pos

section
variable [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.OffFixedPieceCharacterization] [Fact BubbleGluing.FaceBaseIsPathConnected] [Fact BubbleGluing.ClosedPieceMapCompatible] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold]
  [Fact BubbleGluing.MiddleDomainPropertiesHold] (hg : g.IsAdmissible) [ClosedFourManifold X] (M : QuotientModel g C X)

include hg in
lemma isPathConnected_familyParams {D : TubeFace} (hD : IsVertical D) : IsPathConnected (familyParams M D) := by
  have hA : g.NormalizedTubeChartProperties := (Fact.out : BubbleGluing.TubeStripPropertiesHold) g hg
  have hN : g.TubeNeighborProperties := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  apply (Fact.out : BubbleGluing.FaceBaseIsPathConnected) g hg D
  · rintro ⟨N, w⟩ ⟨-, hw0, hw1, hwj⟩
    have hMem := ((Fact.out : BubbleGluing.TubeCoordMembership) g hg D (circleProdEmb (N, w)) (circleProdEmb_fst_ne_zero _) hw0 hw1).2.1 (norm_circleProdEmb_fst _)
    obtain ⟨hd, hPc⟩ := hMem.mpr fun j => (hwj j).le
    have hlr : g.scaledLogNorm (circleProdEmb (N, w)).1 = 0 := scaledLogNorm_eq_zero_of_norm_eq_one (norm_circleProdEmb_fst _)
    have her : ∀ j, 0 < g.neighborOffset D j (circleProdEmb (N, w)).2 := fun j => lt_of_le_of_lt (cutLevel_nonneg hD j) (hwj j)
    have hY := ((Fact.out : BubbleGluing.OffFixedPieceCharacterization) g hg C X M).1 _ (middlePieceAwayFromCorners_subset_setOfLogRadiusGe_zero hPc)
      (truncLogRadius_normalizedTubeChart_pos hA hN hD (ne_horizontalNeg_of_isVertical hD) hd hlr her) (truncLogRadius_normalizedTubeChart_pos hA hN hD (ne_horizontalDeck_of_isVertical hD) hd hlr her)
    exact ⟨hw0, hw1, hd, hPc, hY.2⟩
  · rintro ⟨N, w⟩ ⟨hw0, hw1, hd, hY⟩
    have hMem := ((Fact.out : BubbleGluing.TubeCoordMembership) g hg D (circleProdEmb (N, w)) (circleProdEmb_fst_ne_zero _) hw0 hw1).2.1 (norm_circleProdEmb_fst _)
    exact ⟨trivial, hw0, hw1, hMem.mp ⟨hd, hY.1⟩⟩

lemma mem_tubeStrip_one_of_scaledLogNorm_eq_zero {D : TubeFace} {p : ComplexTwoSpace} (h : p ∈ g.tubeStrip D 50) (h0 : g.scaledLogNorm p.1 = 0) : p ∈ g.tubeStrip D 1 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h0]; norm_num, h.2.2.2.2.2⟩

lemma mem_tubeStrip_fifty_of_mem_tubeStrip_one {D : TubeFace} {p : ComplexTwoSpace} (h : p ∈ g.tubeStrip D 1) : p ∈ g.tubeStrip D 50 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by linarith [h.2.2.2.2.1], h.2.2.2.2.2⟩

variable {D D' : TubeFace} {W : ComplexTwoSpace → ComplexTwoSpace} {β : Bool} (hD : IsVertical D) (hD' : IsVertical D')
  (hmap : g.IsStripGluingMap D D' W)
  (her : ∀ p ∈ g.tubeStrip D 1, (∀ j, 0 ≤ g.neighborOffset D j p.2) → ∀ j, 0 ≤ g.neighborOffset D' j (W p).2)
  (hrel : ∀ p ∈ g.normalizedTubeDomain D, W p ∈ g.normalizedTubeDomain D' → g.scaledLogNorm p.1 < 1 → g.normalizedTubeChart D p ∈ g.middleDomain →
    g.normalizedTubeChart D' (W p) ∈ g.middleDomain → g.RelAfterSectors ((.middle, true), g.normalizedTubeChart D p) ((.middle, β), g.normalizedTubeChart D' (W p)))

include hg hD hD' hmap her hrel in
lemma circleProdEmb_mem_and_sameQuotient {q : Circle × ℂ} (hq : q ∈ familyParams M D) :
    circleProdEmb q ∈ g.normalizedTubeDomain D ∧ circleProdEmb q ∈ g.tubeStrip D 1 ∧ W (circleProdEmb q) ∈ g.tubeStrip D' 1 ∧ W (circleProdEmb q) ∈ g.normalizedTubeDomain D' ∧
    g.normalizedTubeChart D (circleProdEmb q) ∈ M.offFixedPiece ∧ g.normalizedTubeChart D' (W (circleProdEmb q)) ∈ M.offFixedPiece ∧
    M.SameQuotient (g.normalizedTubeChart D (circleProdEmb q)) (g.normalizedTubeChart D' (W (circleProdEmb q))) := by
  have hMt := (Fact.out : BubbleGluing.MiddleDomainPropertiesHold) g hg
  obtain ⟨h0, h1, hd, hY⟩ := hq
  have hlr : g.scaledLogNorm (circleProdEmb q).1 = 0 := scaledLogNorm_eq_zero_of_norm_eq_one (norm_circleProdEmb_fst q)
  have hMtq : g.normalizedTubeChart D (circleProdEmb q) ∈ g.middleDomain := ((Fact.out : BubbleGluing.ClosedPieceMapCompatible) g hg C X M).2.1 hY.1
  have hS : circleProdEmb q ∈ g.tubeStrip D 1 :=
    mem_tubeStrip_one_of_scaledLogNorm_eq_zero ((hMt.mem_middleDomain_iff_mem_tubeStrip D _ (by rw [hlr]; norm_num)).mp ⟨hd, hMtq⟩) hlr
  obtain ⟨hWlg, -⟩ := hmap.2 _ hS
  have hW : W (circleProdEmb q) ∈ g.tubeStrip D' 1 := hmap.1.mapsTo hS
  have hWlr : g.scaledLogNorm (W (circleProdEmb q)).1 = 0 := by rw [hWlg, hlr, neg_zero]
  obtain ⟨hWd, hMt'⟩ := (hMt.mem_middleDomain_iff_mem_tubeStrip D' _ (by rw [hWlr]; norm_num)).mpr (mem_tubeStrip_fifty_of_mem_tubeStrip_one hW)
  have herq : ∀ j, 0 ≤ g.neighborOffset D j (circleProdEmb q).2 := fun j =>
    le_trans (cutLevel_nonneg hD j) ((((Fact.out : BubbleGluing.TubeCoordMembership) g hg D (circleProdEmb q) (circleProdEmb_fst_ne_zero q) h0 h1).2.1
      (norm_circleProdEmb_fst q)).mp ⟨hd, hY.1⟩ j)
  have hPP : g.normalizedTubeChart D' (W (circleProdEmb q)) ∈ g.setOfLogRadiusGe 0 :=
    ((((Fact.out : BubbleGluing.TubeCoordMembership) g hg D' _ hW.1 hW.2.1 hW.2.2.1).1 (by rw [hWlr]; norm_num)).mpr
      ⟨hWlr.ge, fun j => by rw [hWlr]; exact neighborLogRadius_zero_nonneg hD' j (her _ hS herq j)⟩).2
  have hQ := sameQuotient_of_relAfterSectors_middle M hMtq hMt' β (hrel _ hd hWd hS.2.2.2.2.1 hMtq hMt')
  refine ⟨hd, hS, hW, hWd, offFixedPieceAwayFromCorners_subset M hY, ⟨hPP, ?_⟩, hQ⟩
  have hoff := hY.2
  rcases hQ with h | h
  · rw [h]; exact hoff
  · rw [h, M.tubularInvolution.involution_involution]; exact fun h' => hoff h'.symm

include hg hD hD' hmap her hrel in
theorem isRelatedPairFamily_faceGluedPair_of_phase_eq (d : ℝ)
    (hph : ∀ p ∈ g.normalizedTubeDomain D, ‖p.1‖ = 1 → W p ∈ g.normalizedTubeDomain D' →
      phase (g.normalizedTubeChart D' (W p)).1 = Circle.exp d * phase (g.normalizedTubeChart D p).1) :
    IsRelatedPairFamily (Y := M.offFixedPiece) (R := M.SameQuotient) (fun u u' d' => M.FaceGluedPair D D' W u u' ∧ d' = d) := by
  have : PathConnectedSpace (familyParams M D) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_familyParams hg M hD)
  have hA : g.NormalizedTubeChartProperties := (Fact.out : BubbleGluing.TubeStripPropertiesHold) g hg
  have F := fun q (hq : q ∈ familyParams M D) => circleProdEmb_mem_and_sameQuotient hg M hD hD' hmap her hrel hq
  have h0 : ∀ q : familyParams M D, ContinuousAt (fun q : familyParams M D => circleProdEmb q.1) q := fun q =>
    (continuous_circleProdEmb.comp continuous_subtype_val).continuousAt
  have hca : Continuous fun q : familyParams M D => g.normalizedTubeChart D (circleProdEmb q.1) := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    exact ContinuousAt.comp (f := fun q : familyParams M D => circleProdEmb q.1)
      (continuousAt_of_isSmoothLocalDiffeomorphAt (hA.isSmoothLocalDiffeomorphAt_normalizedTubeChart D _ (F q.1 q.2).1)) (h0 q)
  have hcb : Continuous fun q : familyParams M D => g.normalizedTubeChart D' (W (circleProdEmb q.1)) := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    have h1 := continuousAt_of_isSmoothLocalDiffeomorphAt (hA.isSmoothLocalDiffeomorphAt_normalizedTubeChart D' _ (F q.1 q.2).2.2.2.1)
    have h2 := continuousAt_of_isSmoothLocalDiffeomorphAt (hmap.2 _ (F q.1 q.2).2.1).2
    exact ContinuousAt.comp (f := fun q : familyParams M D => W (circleProdEmb q.1)) h1
      (ContinuousAt.comp (f := fun q : familyParams M D => circleProdEmb q.1) h2 (h0 q))
  let f : RelatedPairFamily M.offFixedPiece M.SameQuotient :=
    { Param := familyParams M D
      fst := ⟨fun q => ⟨g.normalizedTubeChart D (circleProdEmb q.1), (F q.1 q.2).2.2.2.2.1⟩, hca.subtype_mk _⟩
      snd := ⟨fun q => ⟨g.normalizedTubeChart D' (W (circleProdEmb q.1)), (F q.1 q.2).2.2.2.2.2.1⟩, hcb.subtype_mk _⟩
      rel := fun q => (F q.1 q.2).2.2.2.2.2.2
      argChange := ContinuousMap.const _ d
      phase_snd_eq_exp_mul := fun q => hph _ (F q.1 q.2).1 (norm_circleProdEmb_fst q.1) (F q.1 q.2).2.2.2.1 }
  refine ⟨f, fun u u' d' => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨q, hq⟩, rfl, rfl, rfl⟩
    exact ⟨⟨circleProdEmb q, hq.2.2.1, norm_circleProdEmb_fst q, hq.2.2.2, rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨p, hp, hn, hu, rfl, rfl⟩, rfl⟩
    have hq : ((toCircle p.1 hn, p.2) : Circle × ℂ) ∈ familyParams M D := ⟨hp.1, hp.2.1, hp, hu⟩
    exact ⟨⟨_, hq⟩, rfl, rfl, rfl⟩

end

end MonopoleEquations.VerticalPairFamilies
