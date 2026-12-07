import MonopoleEquations.QuotientGluingModel.SectorPathRealBounds
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorPaths
open MonopoleEquations.BubbleGluing

section
variable {g : GluingData} (hg : g.IsAdmissible)
include hg

theorem normalizedTubeChart_mem_tube {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) : g.normalizedTubeChart D p ∈ tube g.params D :=
  ⟨g.fromNormalized D p, hp.2.2, rfl⟩

theorem inSector_normalizedTubeChart (i : Fin 6) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain (g.sectors i).chartFace)
    (hT : g.normalizedTubeChart (g.sectors i).chartFace p ∈ tube g.params (g.sectors i).adjacentFace) :
    g.InSector i (g.normalizedTubeChart (g.sectors i).chartFace p) ((g.sectors i).chart (g.fromNormalized (g.sectors i).chartFace p)) :=
  ⟨hT, g.fromNormalized _ p, hp.2.2, rfl, rfl⟩

variable [Fact BubbleGluing.TubeCoordMembership]
theorem normalizedTubeChart_mem_setOfLogRadiusGe (D : TubeFace) {p : ComplexTwoSpace} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1) (hlt : g.scaledLogNorm p.1 < 50)
    (h0 : 0 ≤ g.scaledLogNorm p.1) (hj : ∀ j, 0 ≤ neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.setOfLogRadiusGe 0 :=
  (((Fact.out : BubbleGluing.TubeCoordMembership) g hg D p h1 h2 h3).1 hlt).mpr ⟨h0, hj⟩

theorem normalizedTubeChart_mem_middlePieceAwayFromCorners (D : TubeFace) {p : ComplexTwoSpace} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1) (hn : ‖p.1‖ = 1)
    (hj : ∀ j, cutLevel D j ≤ g.neighborOffset D j p.2) : p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middlePieceAwayFromCorners :=
  (((Fact.out : BubbleGluing.TubeCoordMembership) g hg D p h1 h2 h3).2.1 hn).mpr hj
end

section
variable {g : GluingData} (hg : g.IsAdmissible) [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold]
include hg

theorem truncLogRadius_normalizedTubeChart_pos (D D' : TubeFace) (hne : D ≠ D') {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (her : ∀ j, neighbor D j = D' → 0 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)) :
    0 < g.truncLogRadius D' 1 (g.normalizedTubeChart D p) := by
  have hS : g.NormalizedTubeChartProperties := (Fact.out : BubbleGluing.TubeStripPropertiesHold) g hg
  have hN : g.TubeNeighborProperties := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  by_cases hT : g.normalizedTubeChart D p ∈ tube g.params D'
  · rw [← hS.image_normalizedTubeChart D'] at hT
    obtain ⟨p', hp', he⟩ := hT
    rw [← he, hS.truncLogRadius_normalizedTubeChart D' 1 p' hp']
    obtain ⟨j, hj1, hj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' hne p hp p' hp' he.symm
    rw [hj]; exact lt_min (her j hj1.symm) one_pos
  · rw [hS.truncLogRadius_of_not_mem_tube D' 1 _ hT]; exact one_pos

theorem continuousAt_normalizedTubeChart (D : TubeFace) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) : ContinuousAt (g.normalizedTubeChart D) p :=
  (((Fact.out : BubbleGluing.TubeStripPropertiesHold) g hg).isSmoothLocalDiffeomorphAt_normalizedTubeChart D p hp).contMDiffAt.continuousAt

theorem continuous_normalizedTubeChart_comp_path (D : TubeFace) {f : ℝ → ComplexTwoSpace} (hf : Continuous f)
    (hd : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f s ∈ g.normalizedTubeDomain D) :
    Continuous fun s : unitInterval => g.normalizedTubeChart D (f s) := by
  rw [continuous_iff_continuousAt]; intro s
  exact ContinuousAt.comp (g := g.normalizedTubeChart D) (f := fun s : unitInterval => f s)
    (continuousAt_normalizedTubeChart hg D (hd s s.2.1 s.2.2)) (hf.comp continuous_subtype_val).continuousAt
end

section
variable {g : GluingData} (hg : g.IsAdmissible) {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [ClosedFourManifold X] (M : QuotientModel g C X)
include hg

theorem mem_offFixedPiece_of_truncLogRadius_pos [Fact BubbleGluing.OffFixedPieceCharacterization] {u : ComplexTwoSpace} (hu : u ∈ g.setOfLogRadiusGe 0) (h13 : 0 < g.truncLogRadius .horizontalNeg 1 u)
    (h23 : 0 < g.truncLogRadius .horizontalDeck 1 u) : u ∈ M.offFixedPiece :=
  ((Fact.out : BubbleGluing.OffFixedPieceCharacterization) g hg C X M).1 u hu h13 h23

theorem normalizedTubeChart_horizontalNeg_mem_offFixedPiece [Fact BubbleGluing.OffFixedPieceCharacterization] {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (h1 : ‖p.1‖ = 1)
    (hc : g.normalizedTubeChart .horizontalNeg p ∈ g.middlePieceAwayFromCorners) (h2 : ‖p.2‖ ≠ 1) : g.normalizedTubeChart .horizontalNeg p ∈ M.offFixedPiece :=
  (((Fact.out : BubbleGluing.OffFixedPieceCharacterization) g hg C X M).2.2.1 p hp h1 hc).mpr h2

omit hg in
theorem mem_offFixedPieceAwayFromCorners_of_mem {u : ComplexTwoSpace} (hc : u ∈ g.middlePieceAwayFromCorners) (hY : u ∈ M.offFixedPiece) : u ∈ M.offFixedPieceAwayFromCorners := ⟨hc, hY.2⟩

theorem mem_cellSliceSet_of_inSector [Fact BubbleGluing.ClosedPieceMapCompatible] [Fact BubbleGluing.ParameterBoundsHold] {i : Fin 6} (hK : (g.sectors i).endPiece = .secondEnd) {u κ : ComplexTwoSpace}
    (hu : u ∈ g.setOfLogRadiusGe 0) (hs : g.InSector i u κ) (hka : g.scaledLogNormRadius κ < 40) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hκ : κ = ((α : ℂ), -(β : ℂ))) : u ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 1) sliceTorusPoint := by
  have hP : g.CutoffProfileProperties := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  obtain ⟨hKd, hm⟩ := ((Fact.out : BubbleGluing.ClosedPieceMapCompatible) g hg C X M).2.2.2 i u hu κ hs hka
  refine ⟨(g.scaledLogNorm κ.1, g.scaledLogNorm κ.2), hka, ?_⟩
  have hk : M.endCellChart 1 (sliceTorusPoint, (g.scaledLogNorm κ.1, g.scaledLogNorm κ.2)) = M.pieceMap (.secondEnd, true) κ := by
    subst hκ
    show M.pieceMap _ (polarPoint _ _ _) = _
    rw [polarPoint_scaledLogNorm_sliceTorusPoint hP hα hβ]; rfl
  rw [hk]
  rw [hK] at hm
  cases hf : (g.sectors i).flipsLabel
  · left; rw [hm, hf]; rfl
  · right; rw [hm, hf, M.involution_pieceMap (.secondEnd, true) κ hKd]; rfl
end

end MonopoleEquations.SectorPaths
