import MonopoleEquations.GeometricFamilyAssembly.FillingChartImage
open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluedChartAtlas
open MonopoleEquations.BubbleGluing
variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ}

theorem exists_chartMap_eq_quotientMap_of_ne_centralRegion [Fact SameImageCriteria] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (hU : ModelFrameRegionProperties c 𝔞.gluingData) (i : BubbleGluing.ChartKind) (u : RealFourSpace)
    (hu : u ∈ 𝔞.chartDomain i) (hi : i ≠ .centralRegion) : ∃ x, 𝔞.quotientModel.tubularInvolution.involution x ≠ x ∧ 𝔞.chartMap i u = 𝔞.quotientFilling.quotientMap x := by
  obtain ⟨P1, -, P3, -⟩ := (Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU
  cases i
  · exact ⟨_, (P1 ((.middle, true), realFourSpaceToComplexPair u) hu.1 (fun _ => hu)).1, rfl⟩
  · exact ⟨_, (P1 ((.firstEnd, true), realFourSpaceToComplexPair u) hu (fun h => by cases h)).1, rfl⟩
  · exact ⟨_, (P1 ((.secondEnd, true), realFourSpaceToComplexPair u) hu (fun h => by cases h)).1, rfl⟩
  · exact ⟨_, (P3 u (Or.inl hu)).2.1, rfl⟩
  · exact ⟨_, (P3 _ (Or.inr ⟨u, hu.1, hu.2, rfl⟩)).2.1, rfl⟩
  · exact absurd rfl hi

theorem chartMap_filling_ne_quotientMap_pieceMap [Fact SameImageCriteria] [Fact ExtendedCoverMapProperties] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (hU : ModelFrameRegionProperties c 𝔞.gluingData)
    (a0 : LabeledPiece × ComplexTwoSpace) (h0 : a0.2 ∈ 𝔞.gluingData.pieceDomain a0.1) (hM : a0.1.1 = .middle → a0.2 ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5))
    (y : RealFourSpace) (hTP : y ∈ prongChartDomain) (hpz : TubeModelGeometry.evenCoordsToComplex y ≠ 0) :
    𝔞.chartMap .filling y ≠ 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap a0.1 a0.2) := by
  obtain ⟨P1, -, P3, -⟩ := (Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU
  have hPi := (Fact.out : ExtendedCoverMapProperties) 𝔞.gluingData 𝔞.isAdmissible 𝔞.extendedCollar.collar 𝔞.modelSpace 𝔞.quotientModel
  intro heq
  obtain ⟨-, hτ, -⟩ := P3 (𝔞.extendedCollar.collarChart y) (Or.inr ⟨y, hTP, hpz, rfl⟩)
  obtain ⟨-, hq0, -, -, hlast⟩ := P1 a0 h0 hM
  obtain ⟨b, hb⟩ := hlast _ hτ (heq.trans hq0)
  obtain ⟨as, hZ, hnot⟩ := 𝔞.collarGeometry.exists_hasExtendedCoverCoords_not_mem_modelFrameRegion y hTP
  have hpe := hPi.2.1 _ _ hZ
  have hU0 : a0.2 ∈ 𝔞.gluingData.pieceDomain (a0.1.1, b) := by
    obtain ⟨⟨p, b'⟩, u⟩ := a0
    cases p <;> exact h0
  have hasM : as.1.1 = .middle ∧ as.2 ∈ 𝔞.gluingData.pieceDomain as.1 := by
    obtain ⟨hMt, h | h⟩ := hZ
    · rw [h.1]; exact ⟨rfl, hMt⟩
    · rw [h.1]; exact ⟨rfl, hMt⟩
  have hR : 𝔞.gluingData.RelAfterSectors ((a0.1.1, b), a0.2) as :=
    (𝔞.quotientModel.isQuotientPresentation.eq_iff_rel _ _ _ hU0 _ hasM.2).1 (hb.symm.trans hpe)
  exact hnot ((P1 ((a0.1.1, b), a0.2) hU0 hM).2.2.1 as hR hasM.1)

theorem chartMap_filling_ne_chartMap_expChart [Fact SameImageCriteria] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (hU : ModelFrameRegionProperties c 𝔞.gluingData) (u : RealFourSpace)
    (hu : u ∈ 𝔞.collarGeometry.chartDomain) (y : RealFourSpace) (hTP : y ∈ prongChartDomain) (hpz : TubeModelGeometry.evenCoordsToComplex y ≠ 0) (hrr : evenCoordsNorm y ≤ TubeModelGeometry.invTubeRadius / 2) :
    𝔞.chartMap .filling y ≠ 𝔞.chartMap .expChart u := by
  intro heq
  obtain ⟨-, -, P3, -⟩ := (Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU
  obtain ⟨hZu, hτu, -⟩ := P3 u (Or.inl hu)
  obtain ⟨-, -, H⟩ := P3 (𝔞.extendedCollar.collarChart y) (Or.inr ⟨y, hTP, hpz, rfl⟩)
  have hrel := (H u hZu).2 hτu heq
  have := 𝔞.collarGeometry.evenCoordsNorm_gt_of_isDeckOrFoldRelated u hu y hTP hrel
  rw [invTubeRadius_eq] at hrr; linarith

theorem evenCoordsNorm_eq_of_chartMap_filling_eq [Fact SameImageCriteria] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (hU : ModelFrameRegionProperties c 𝔞.gluingData) (u : RealFourSpace)
    (huT : u ∈ prongChartDomain) (hpzu : TubeModelGeometry.evenCoordsToComplex u ≠ 0) (y : RealFourSpace) (hTP : y ∈ prongChartDomain) (hpz : TubeModelGeometry.evenCoordsToComplex y ≠ 0)
    (heq : 𝔞.chartMap .filling y = 𝔞.chartMap .filling u) : evenCoordsNorm u = evenCoordsNorm y := by
  obtain ⟨-, -, P3, P4, -⟩ := (Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU
  obtain ⟨hZu, hτu, -⟩ := P3 (𝔞.extendedCollar.collarChart u) (Or.inr ⟨u, huT, hpzu, rfl⟩)
  obtain ⟨-, -, H⟩ := P3 (𝔞.extendedCollar.collarChart y) (Or.inr ⟨y, hTP, hpz, rfl⟩)
  have hrel := (H _ hZu).2 hτu heq
  obtain ⟨a, b, h | h⟩ := (P4 y hTP u huT).1 hrel
  · rw [h]; simp [evenCoordsNorm, evenCoordsToComplex_angleShift]
  · rw [h]; simp [evenCoordsNorm, evenCoordsToComplex_angleShift, evenCoordsToComplex_negPlaneInvolution]

theorem chartMap_mem_complementImageClosedBall [Fact SameImageCriteria] [Fact ExtendedCoverMapProperties] [Fact TubeModelGeometry.TubeAndFillingCharts] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η)
    (hU : ModelFrameRegionProperties c 𝔞.gluingData) (i : BubbleGluing.ChartKind) (u : RealFourSpace) (hu : u ∈ 𝔞.chartDomain i) (hi : i ≠ .centralRegion)
    (hP : i = .filling → TubeModelGeometry.invTubeRadius / 2 < evenCoordsNorm u) : 𝔞.chartMap i u ∈ 𝔞.complementImageClosedBall := by
  rintro ⟨⟨t, v⟩, ⟨-, hv⟩, he⟩
  have hv4 : ‖v‖ ≤ 1 / 4 := mem_closedBall_zero_iff.1 hv
  by_cases hv0 : v = 0
  · subst hv0
    obtain ⟨x, hx, hqx⟩ := exists_chartMap_eq_quotientMap_of_ne_centralRegion 𝔞 hU i u hu hi
    exact 𝔞.quotientFilling.quotientMap_ne_solidTorusMap_zero x t hx (he.trans hqx).symm
  · obtain ⟨y, hTP, hpz, hrr, hy⟩ := exists_chartMap_filling_eq_solidTorusMap 𝔞 hU t v hv0 hv4
    have hyu : 𝔞.chartMap .filling y = 𝔞.chartMap i u := hy.trans he
    cases i
    · exact chartMap_filling_ne_quotientMap_pieceMap 𝔞 hU ((.middle, true), realFourSpaceToComplexPair u) hu.1 (fun _ => hu) y hTP hpz hyu
    · exact chartMap_filling_ne_quotientMap_pieceMap 𝔞 hU ((.firstEnd, true), realFourSpaceToComplexPair u) hu (fun h => by cases h) y hTP hpz hyu
    · exact chartMap_filling_ne_quotientMap_pieceMap 𝔞 hU ((.secondEnd, true), realFourSpaceToComplexPair u) hu (fun h => by cases h) y hTP hpz hyu
    · exact chartMap_filling_ne_chartMap_expChart 𝔞 hU u hu y hTP hpz hrr hyu
    · have h1 := evenCoordsNorm_eq_of_chartMap_filling_eq 𝔞 hU u hu.1 hu.2 y hTP hpz hyu
      have h2 := hP rfl
      linarith
    · exact hi rfl

end MonopoleEquations.GluedChartAtlas
