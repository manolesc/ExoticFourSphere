import MonopoleEquations.QuotientGluingModel.HorizontalGluingCutoffBounds
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalGluingFamily
open MonopoleEquations.BubbleGluing

def circleProdPoint (p : Circle × ℂ) : ComplexTwoSpace := ((p.1 : ℂ), p.2)

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def familyBase (M : QuotientModel g C X) : Set (Circle × ℂ) :=
  {p | circleProdPoint p ∈ g.normalizedTubeDomain .horizontal ∧ g.normalizedTubeChart .horizontal (circleProdPoint p) ∈ M.offFixedPieceAwayFromCorners}

theorem norm_circleProdPoint_fst (p : Circle × ℂ) : ‖(circleProdPoint p).1‖ = 1 := Circle.norm_coe _

theorem scaledLogNorm_circleProdPoint_fst (g : GluingData) (p : Circle × ℂ) : g.scaledLogNorm (circleProdPoint p).1 = 0 := by
  simp [GluingData.scaledLogNorm, logNorm, norm_circleProdPoint_fst]

theorem cutLevel_horizontal_nonneg (j : Fin 3) : 0 ≤ cutLevel .horizontal j := by
  fin_cases j <;> simp [cutLevel]

theorem truncLogRadius_pos_of_cutLevel_lt_neighborOffset [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] (hg : g.IsAdmissible) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontal)
    (hlr : g.scaledLogNorm p.1 = 0) (hlo : ∀ j, cutLevel .horizontal j < g.neighborOffset .horizontal j p.2) (D' : TubeFace)
    (hD' : D' = .horizontalNeg ∨ D' = .horizontalDeck) : 0 < g.truncLogRadius D' 1 (g.normalizedTubeChart .horizontal p) := by
  have S := (Fact.out : BubbleGluing.TubeStripPropertiesHold) g hg
  have Nb := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  by_cases hu : g.normalizedTubeChart .horizontal p ∈ tube g.params D'
  · rw [← S.image_normalizedTubeChart D'] at hu
    obtain ⟨p', hp', hpu⟩ := hu
    rw [← hpu, S.truncLogRadius_normalizedTubeChart D' 1 p' hp']
    have hne : TubeFace.horizontal ≠ D' := by rcases hD' with rfl | rfl <;> decide
    obtain ⟨j, hj, hlg, -⟩ := Nb.neighbor_of_normalizedTubeChart_eq .horizontal D' hne p hp p' hp' hpu.symm
    rcases hD' with rfl | rfl
    · fin_cases j <;> simp [neighbor] at hj
    · fin_cases j <;> simp [neighbor] at hj
      have := hlo 2
      simp only [cutLevel] at this
      rw [lt_min_iff]; refine ⟨?_, one_pos⟩
      rw [hlg, hlr]; simp [neighborLogRadius]
      simpa using this
  · rw [S.truncLogRadius_of_not_mem_tube D' 1 _ hu]; exact one_pos

theorem isPathConnected_familyBase [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.OffFixedPieceCharacterization] [Fact BubbleGluing.FaceBaseIsPathConnected] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] [ClosedFourManifold X]
    (hg : g.IsAdmissible) (M : QuotientModel g C X) : IsPathConnected (familyBase M) := by
  have IM := (Fact.out : BubbleGluing.TubeCoordMembership) g hg
  apply (Fact.out : BubbleGluing.FaceBaseIsPathConnected) g hg .horizontal (familyBase M)
  · rintro ⟨N, w⟩ ⟨-, hw⟩
    obtain ⟨h0, h1, hlo⟩ := hw
    have hN0 : (circleProdPoint (N, w)).1 ≠ 0 := Circle.coe_ne_zero _
    obtain ⟨hd, hPc⟩ := ((IM .horizontal (circleProdPoint (N, w)) hN0 h0 h1).2.1 (norm_circleProdPoint_fst _)).2 (fun j => (hlo j).le)
    refine ⟨hd, hPc, ?_⟩
    exact (((Fact.out : BubbleGluing.OffFixedPieceCharacterization) g hg C X M).1 _ hPc.1
      (truncLogRadius_pos_of_cutLevel_lt_neighborOffset hg _ hd (scaledLogNorm_circleProdPoint_fst g _) hlo .horizontalNeg (Or.inl rfl))
      (truncLogRadius_pos_of_cutLevel_lt_neighborOffset hg _ hd (scaledLogNorm_circleProdPoint_fst g _) hlo .horizontalDeck (Or.inr rfl))).2
  · rintro ⟨N, w⟩ ⟨hd, hY⟩
    have h0 : w ≠ 0 := hd.1
    have h1 : w ≠ 1 := hd.2.1
    exact ⟨mem_univ _, h0, h1,
      ((IM .horizontal (circleProdPoint (N, w)) (Circle.coe_ne_zero _) h0 h1).2.1 (norm_circleProdPoint_fst _)).1 ⟨hd, hY.1⟩⟩

theorem mem_middleDomain_of_mem_tubeStrip [Fact BubbleGluing.MiddleDomainPropertiesHold] (hg : g.IsAdmissible) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (((Fact.out : BubbleGluing.MiddleDomainPropertiesHold) g hg).mem_middleDomain_iff_mem_tubeStrip D p (by linarith [hp.2.2.2.2.1])).2
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by linarith [hp.2.2.2.2.1], hp.2.2.2.2.2⟩

theorem circleProdPoint_mem_tubeStrip_horizontal [Fact BubbleGluing.ClosedPieceMapCompatible] [Fact BubbleGluing.MiddleDomainPropertiesHold] [ClosedFourManifold X] (hg : g.IsAdmissible) (M : QuotientModel g C X)
    {p : Circle × ℂ} (hp : p ∈ familyBase M) : circleProdPoint p ∈ g.tubeStrip .horizontal 1 := by
  have hMt : g.normalizedTubeChart .horizontal (circleProdPoint p) ∈ g.middleDomain := ((Fact.out : BubbleGluing.ClosedPieceMapCompatible) g hg C X M).2.1 hp.2.1
  have h2 := (((Fact.out : BubbleGluing.MiddleDomainPropertiesHold) g hg).mem_middleDomain_iff_mem_tubeStrip .horizontal (circleProdPoint p) (by rw [scaledLogNorm_circleProdPoint_fst]; norm_num)).1 ⟨hp.1, hMt⟩
  exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, by rw [scaledLogNorm_circleProdPoint_fst]; norm_num, h2.2.2.2.2.2⟩

theorem horizontalGluingMap_mem_tubeStrip_of_mem_tubeStrip [Fact BubbleGluing.GluingMapsAreStripGluingMaps] (hg : g.IsAdmissible) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontal 1) (hlr : g.scaledLogNorm p.1 = 0) :
    horizontalGluingMap p ∈ g.tubeStrip .horizontalNegDeck 1 ∧ g.scaledLogNorm (horizontalGluingMap p).1 = 0 ∧ IsSmoothLocalDiffeomorphAt horizontalGluingMap p := by
  obtain ⟨⟨hbij, hW⟩, -⟩ := (Fact.out : BubbleGluing.GluingMapsAreStripGluingMaps) g hg
  have := hW _ hp
  exact ⟨hbij.mapsTo hp, by rw [this.1, hlr, neg_zero], this.2⟩

theorem localCoordAtOne_conj (w : ℂ) : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by
  simp [localCoordAtOne, map_div₀, map_ofNat]

theorem neighborOffset_horizontalNegDeck_conj (g : GluingData) (w : ℂ) (j : Fin 3) : g.neighborOffset .horizontalNegDeck j (conj w) = g.neighborOffset .horizontal j w := by
  fin_cases j <;> simp [GluingData.neighborOffset, GluingData.scaledLogNorm, logNorm, localCoordAtOne_conj]

theorem normalizedTubeChart_mem_setOfLogRadiusGe_zero [Fact BubbleGluing.TubeCoordMembership] (hg : g.IsAdmissible) {q : ComplexTwoSpace} (hq : q ∈ g.tubeStrip .horizontalNegDeck 1) (hlr : g.scaledLogNorm q.1 = 0)
    (her : ∀ j, 0 ≤ g.neighborOffset .horizontalNegDeck j q.2) : g.normalizedTubeChart .horizontalNegDeck q ∈ g.setOfLogRadiusGe 0 := by
  refine ((((Fact.out : BubbleGluing.TubeCoordMembership) g hg .horizontalNegDeck q hq.1 hq.2.1 hq.2.2.1).1
    (by rw [hlr]; norm_num)).2 ⟨hlr.ge, fun j => ?_⟩).2
  rw [hlr]
  have := her j
  fin_cases j <;> simp [neighborLogRadius] at this ⊢ <;> linarith

theorem closedPieceMap_of_mem_middleDomain (M : QuotientModel g C X) {v : ComplexTwoSpace} (hv : v ∈ g.middleDomain) : M.closedPieceMap v = M.pieceMap (.middle, true) v := by
  simp [QuotientModel.closedPieceMap, hv]

theorem closedPieceMap_eq_involution_of_horizontalGluingMap (M : QuotientModel g C X) {u u' : ComplexTwoSpace} (hu : u ∈ g.middleDomain) (hu' : u' ∈ g.middleDomain) {p p' : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain .horizontal) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNegDeck) (hpu : g.normalizedTubeChart .horizontal p = u)
    (hpu' : g.normalizedTubeChart .horizontalNegDeck p' = u') (hlr : g.scaledLogNorm p.1 < 1) (hW : p' = horizontalGluingMap p) :
    M.closedPieceMap u' = M.tubularInvolution.involution (M.closedPieceMap u) := by
  have hR : g.RelAfterSectors ((.middle, true), u) ((.middle, false), u') := by
    have hG : g.PairGluingSymm ((.middle, true), u) ((.middle, false), u') :=
      Or.inl (Or.inl ⟨rfl, rfl, rfl, hu, hu', p, hp, p', hp', hpu, hpu', hlr, hW⟩)
    exact Or.inl (Or.inl (Or.inr ⟨_, _, ⟨hu, rfl⟩, hG, ⟨hu', rfl⟩⟩))
  have he := (M.isQuotientPresentation.eq_iff_rel (.middle, true) (.middle, false) u hu u' hu').2 hR
  have hτ := M.involution_pieceMap (.middle, false) u' hu'
  rw [closedPieceMap_of_mem_middleDomain M hu, closedPieceMap_of_mem_middleDomain M hu', he, hτ]; rfl

end MonopoleEquations.HorizontalGluingFamily
