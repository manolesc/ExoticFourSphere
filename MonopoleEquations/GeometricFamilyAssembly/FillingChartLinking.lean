import MonopoleEquations.GeometricFamilyAssembly.ExpChartLinking
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient BubbleGluing
namespace ExpChartLinking

theorem evenCoordsToComplex_negPlaneInvolution (y : RealFourSpace) : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.negPlaneInvolution y) = -TubeModelGeometry.evenCoordsToComplex y := by
  apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, TubeModelGeometry.negPlaneInvolution]

theorem angleShift_apply_zero (a b : ℝ) (y : RealFourSpace) : TubeModelGeometry.angleShift a b y 0 = y 0 := by simp [TubeModelGeometry.angleShift]
theorem angleShift_apply_two (a b : ℝ) (y : RealFourSpace) : TubeModelGeometry.angleShift a b y 2 = y 2 := by simp [TubeModelGeometry.angleShift]

theorem evenCoordsToComplex_angleShift (a b : ℝ) (y : RealFourSpace) : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.angleShift a b y) = TubeModelGeometry.evenCoordsToComplex y := by
  apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, TubeModelGeometry.angleShift]

theorem angleShift_zero (z : RealFourSpace) : TubeModelGeometry.angleShift (((0 : ℤ) : ℝ) * (2 * π)) (((0 : ℤ) : ℝ) * (2 * π)) z = z := by
  ext i; fin_cases i <;> simp [TubeModelGeometry.angleShift]

theorem mem_prongChartDomain_of_coords_eq {y y' : RealFourSpace} (h : y' ∈ prongChartDomain) (h0 : y 0 = y' 0) (h2 : y 2 = y' 2) : y ∈ prongChartDomain := by
  simp only [prongChartDomain, Set.mem_ofPred_eq] at *
  rw [h0, h2]; exact h

section
variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ} (𝔞 : AssemblyData c C₁ C₀ C R η)

theorem isOpen_chartDomain_filling (hframes : ChartFrameSystemExists) (hU : ModelFrameRegionProperties c 𝔞.gluingData) : IsOpen (𝔞.chartDomain .filling) := by
  obtain ⟨F, hF⟩ := (hframes c C₁ C₀ C R η 𝔞 hU).1
  rw [← hF.1]; exact F.isOpen_domain .filling

theorem expChartPoint_collarChart_eq_of_isDeckOrFoldRelated (hPt : SameImageCriteria) (hU : ModelFrameRegionProperties c 𝔞.gluingData) {y y' : RealFourSpace} (hy : y ∈ 𝔞.chartDomain .filling) (hy' : y' ∈ 𝔞.chartDomain .filling)
    (h : IsDeckOrFoldRelated 𝔞.gluingData (𝔞.extendedCollar.collarChart y) (𝔞.extendedCollar.collarChart y')) : 𝔞.expChartPoint (𝔞.extendedCollar.collarChart y) = 𝔞.expChartPoint (𝔞.extendedCollar.collarChart y') :=
  ((expChart_sameImage_iff_isDeckOrFoldRelated 𝔞 hPt hU (Or.inr ⟨y, hy.1, hy.2, rfl⟩)).2.2 _ (expChart_sameImage_iff_isDeckOrFoldRelated 𝔞 hPt hU (Or.inr ⟨y', hy'.1, hy'.2, rfl⟩)).1).1 h

theorem linkedWithEqualValues_filling_of_carries (hPt : SameImageCriteria) (hCa : FrameCarryingLaws) (hframes : ChartFrameSystemExists) (hCut : TubeModelGeometry.CutoffCoordinateBounds) (hU : ModelFrameRegionProperties c 𝔞.gluingData)
    {u : RealFourSpace} (hu : u ∈ 𝔞.chartDomain .filling) {φ : RealFourSpace → RealFourSpace} {sg : ℝ}
    (hcar : ∀ l ε : ℝ, 0 < l → 0 < ε → CarriesFrameFunctionAt (TubeModelGeometry.adaptedFrame (-1) l ε) (TubeModelGeometry.adaptedFrame (-1) l ε) 0 0 φ sg u)
    (hφu : φ u ∈ 𝔞.chartDomain .filling) (hpz : TubeModelGeometry.evenCoordsToComplex (φ u) = TubeModelGeometry.evenCoordsToComplex u ∨ TubeModelGeometry.evenCoordsToComplex (φ u) = -TubeModelGeometry.evenCoordsToComplex u)
    (hrel : ∀ y ∈ 𝔞.chartDomain .filling, φ y ∈ 𝔞.chartDomain .filling → IsDeckOrFoldRelated 𝔞.gluingData (𝔞.extendedCollar.collarChart y) (𝔞.extendedCollar.collarChart (φ y))) :
    𝔞.LinkedWithEqualValues .filling u .filling (φ u) := by
  have hp0 := 𝔞.collarGeometry.parameter_bounds 0
  have hcont : ContinuousAt φ u := ((hcar _ _ hp0.1 hp0.2.2.1).1.self_of_nhds).continuousAt
  have ho := isOpen_chartDomain_filling 𝔞 hframes hU
  have hev : 𝔞.chartMap .filling ∘ φ =ᶠ[𝓝 u] 𝔞.chartMap .filling := by
    filter_upwards [ho.mem_nhds hu, hcont.preimage_mem_nhds (ho.mem_nhds hφu)] with y hy hy'
    exact (expChartPoint_collarChart_eq_of_isDeckOrFoldRelated 𝔞 hPt hU hy hy' (hrel y hy hy')).symm
  obtain ⟨hlink, hf⟩ := hCa.link_of_carries 𝔞.complementImageClosedBall (p := 𝔞.chartMap .filling) (p' := 𝔞.chartMap .filling) (e := 𝔞.chartFrame .filling) (e' := 𝔞.chartFrame .filling)
    (f := fun s => 𝔞.chartPotential s .filling) (f' := fun s => 𝔞.chartPotential s .filling)
    (fun s => ⟨sg, carriesFrameFunctionAt_const_of_zero (𝔞.collarGeometry.prongPotential s) (hcar _ _ (𝔞.collarGeometry.parameter_bounds s).1 (𝔞.collarGeometry.parameter_bounds s).2.2.1)⟩) hev
  have hev2 : ∀ z : ℂ, TubeModelGeometry.innerCutoff (-z) = TubeModelGeometry.innerCutoff z ∧ TubeModelGeometry.outerCutoff (-z) = TubeModelGeometry.outerCutoff z :=
    fun z => ⟨(hCut.2.1 z).1, (hCut.2.1 z).2.1⟩
  have hρ : TubeModelGeometry.innerCutoff (TubeModelGeometry.evenCoordsToComplex u) = TubeModelGeometry.innerCutoff (TubeModelGeometry.evenCoordsToComplex (φ u)) ∧
      TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex u) = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex (φ u)) := by
    rcases hpz with h | h <;> rw [h]
    · exact ⟨rfl, rfl⟩
    · exact ⟨(hev2 _).1.symm, (hev2 _).2.symm⟩
  exact ⟨hlink, hρ.1, fun s => ⟨hf s, rfl, hρ.2⟩⟩

theorem chartsLinkedOnOverlap_filling_filling (hPt : SameImageCriteria) (hCa : FrameCarryingLaws) (hframes : ChartFrameSystemExists) (hCut : TubeModelGeometry.CutoffCoordinateBounds) (hFA : TubeModelGeometry.AdaptedChartFrameProperties)
    (hLF : LinkedWithEqualValuesIsEquivalence) (hU : ModelFrameRegionProperties c 𝔞.gluingData) : 𝔞.ChartsLinkedOnOverlap .filling .filling := by
  intro u hu u' hu' h
  have h3 := expChart_sameImage_iff_isDeckOrFoldRelated 𝔞 hPt hU (Or.inr ⟨u, hu.1, hu.2, rfl⟩)
  have h3' := expChart_sameImage_iff_isDeckOrFoldRelated 𝔞 hPt hU (Or.inr ⟨u', hu'.1, hu'.2, rfl⟩)
  have hrel : IsDeckOrFoldRelated 𝔞.gluingData (𝔞.extendedCollar.collarChart u) (𝔞.extendedCollar.collarChart u') := (h3.2.2 _ h3'.1).2 h3'.2.1 h
  have h4 := (hPt c C₁ C₀ C R η 𝔞 hU).2.2.2.1
  have hFAx : ∀ x, TubeModelGeometry.evenCoordsToComplex x ≠ 0 → ∀ l ε : ℝ, 0 < l → 0 < ε →
      CarriesFrameFunctionAt (TubeModelGeometry.adaptedFrame (-1) l ε) (TubeModelGeometry.adaptedFrame (-1) l ε) 0 0 TubeModelGeometry.negPlaneInvolution (-1) x ∧
      ∀ a b, CarriesFrameFunctionAt (TubeModelGeometry.adaptedFrame (-1) l ε) (TubeModelGeometry.adaptedFrame (-1) l ε) 0 0 (TubeModelGeometry.angleShift a b) 1 x :=
    fun x hx l ε hl hε => ((hFA (-1)).2.2.2.2.2 l ε hl hε).2.2.2.2 x hx |>.2.2
  obtain ⟨a, b, hab | hab⟩ := (h4 u hu.1 u' hu'.1).1 hrel
  · subst hab
    exact linkedWithEqualValues_filling_of_carries 𝔞 hPt hCa hframes hCut hU hu (fun l ε hl hε => (hFAx u hu.2 l ε hl hε).2 _ _) hu'
      (Or.inl (evenCoordsToComplex_angleShift _ _ _))
      (fun y hy hy' => (h4 y hy.1 _ hy'.1).2 ⟨a, b, Or.inl rfl⟩)
  · subst hab
    have htu : TubeModelGeometry.negPlaneInvolution u ∈ 𝔞.chartDomain .filling := by
      refine ⟨mem_prongChartDomain_of_coords_eq hu'.1 (angleShift_apply_zero _ _ _).symm (angleShift_apply_two _ _ _).symm, ?_⟩
      rw [evenCoordsToComplex_negPlaneInvolution]; exact neg_ne_zero.mpr hu.2
    have L1 : 𝔞.LinkedWithEqualValues .filling u .filling (TubeModelGeometry.negPlaneInvolution u) :=
      linkedWithEqualValues_filling_of_carries 𝔞 hPt hCa hframes hCut hU hu (fun l ε hl hε => (hFAx u hu.2 l ε hl hε).1) htu
        (Or.inr (evenCoordsToComplex_negPlaneInvolution u))
        (fun y hy hy' => (h4 y hy.1 _ hy'.1).2 ⟨0, 0, Or.inr (angleShift_zero _).symm⟩)
    have htu2 : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.negPlaneInvolution u) ≠ 0 := htu.2
    have L2 : 𝔞.LinkedWithEqualValues .filling (TubeModelGeometry.negPlaneInvolution u) .filling (TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) (TubeModelGeometry.negPlaneInvolution u)) :=
      linkedWithEqualValues_filling_of_carries 𝔞 hPt hCa hframes hCut hU htu (fun l ε hl hε => (hFAx _ htu2 l ε hl hε).2 _ _) hu'
        (Or.inl (evenCoordsToComplex_angleShift _ _ _))
        (fun y hy hy' => (h4 y hy.1 _ hy'.1).2 ⟨a, b, Or.inl rfl⟩)
    exact ((hLF c C₁ C₀ C R η 𝔞 hU .filling u hu).2 .filling _ htu L1).2 .filling _ hu' L2

theorem chartsLinkedOnOverlap_filling_expChart (hPt : SameImageCriteria) (hCa : FrameCarryingLaws) (hCut : TubeModelGeometry.CutoffCoordinateBounds) (hLF : LinkedWithEqualValuesIsEquivalence) (hU : ModelFrameRegionProperties c 𝔞.gluingData) :
    𝔞.ChartsLinkedOnOverlap .filling .expChart := by
  intro u hu v hv h
  have h3 := expChart_sameImage_iff_isDeckOrFoldRelated 𝔞 hPt hU (Or.inr ⟨u, hu.1, hu.2, rfl⟩)
  have h3v := expChart_sameImage_iff_isDeckOrFoldRelated 𝔞 hPt hU (Or.inl hv)
  have hrel : IsDeckOrFoldRelated 𝔞.gluingData (𝔞.extendedCollar.collarChart u) v := (h3.2.2 v h3v.1).2 h3v.2.1 h
  have hrr := 𝔞.collarGeometry.evenCoordsNorm_gt_of_isDeckOrFoldRelated v hv u hu.1 hrel
  obtain ⟨htU, sg, hpr⟩ := 𝔞.collarGeometry.mem_and_carry_of_three_lt_radius u hu.1 hrr
  obtain ⟨hlink, hf⟩ := hCa.link_of_carries 𝔞.complementImageClosedBall (p := 𝔞.chartMap .filling) (p' := 𝔞.expChartPoint) (e := 𝔞.chartFrame .filling) (e' := 𝔞.collarGeometry.frame)
    (f := fun s => 𝔞.chartPotential s .filling) (f' := 𝔞.collarGeometry.potential) (φ := 𝔞.extendedCollar.collarChart) (fun s => ⟨sg, (hpr s).1⟩)
    Filter.EventuallyEq.rfl
  have hρ : TubeModelGeometry.innerCutoff (TubeModelGeometry.evenCoordsToComplex u) = 1 :=
    (hCut.2.1 (TubeModelGeometry.evenCoordsToComplex u)).2.2.2.2.2.2.2.1 (by unfold evenCoordsNorm at hrr; linarith)
  have L1 : 𝔞.LinkedWithEqualValues .filling u .expChart (𝔞.extendedCollar.collarChart u) :=
    ⟨hlink, hρ, fun s => ⟨hf s, (hpr s).2.1.symm, (hpr s).2.2.symm⟩⟩
  have L2 := linkedWithEqualValues_expChart_of_expChartPoint_eq 𝔞 hPt hCa hU htU hv h
  exact ((hLF c C₁ C₀ C R η 𝔞 hU .filling u hu).2 .expChart _ htU L1).2 .expChart v hv L2

theorem chartsLinkedOnOverlap_filling_of_factors_piecePoint (hPt : SameImageCriteria) (hPiA : ExtendedCoverMapProperties) (hU : ModelFrameRegionProperties c 𝔞.gluingData) (j : ChartKind) (i : GluingPiece)
    (hUj : ∀ v ∈ 𝔞.chartDomain j, realFourSpaceToComplexPair v ∈ 𝔞.gluingData.pieceDomain (i, true) ∧ (i = .middle → realFourSpaceToComplexPair v ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)))
    (hprj : ∀ v, 𝔞.chartMap j v = 𝔞.piecePoint i (realFourSpaceToComplexPair v)) : 𝔞.ChartsLinkedOnOverlap .filling j := by
  intro u hu v hv h
  obtain ⟨a, ha, hna⟩ := 𝔞.collarGeometry.exists_hasExtendedCoverCoords_not_mem_modelFrameRegion u hu.1
  have heq : 𝔞.expChartPoint (𝔞.extendedCollar.collarChart u) = 𝔞.piecePoint i (realFourSpaceToComplexPair v) := by rw [← hprj]; exact h
  exact absurd (mem_modelFrameRegion_of_expChartPoint_eq_piecePoint 𝔞 hPt hPiA hU (Or.inr ⟨u, hu.1, hu.2, rfl⟩) ha i (hUj v hv).1 (hUj v hv).2 heq) hna
end

end ExpChartLinking

open ExpChartLinking in
theorem chartsLinkedOnOverlap_filling_all [Fact SameImageCriteria] [Fact ExtendedCoverMapProperties] [Fact FrameCarryingLaws] [Fact ChartFrameSystemExists] [Fact TubeModelGeometry.CutoffCoordinateBounds]
    [Fact TubeModelGeometry.AdaptedChartFrameProperties] [Fact LinkedWithEqualValuesIsEquivalence] : FillingChartLinked := by
  intro c C₁ C₀ C R η 𝔞 hU
  have hPt : SameImageCriteria := Fact.out
  have hPiA : ExtendedCoverMapProperties := Fact.out
  have hCa : FrameCarryingLaws := Fact.out
  have hframes : ChartFrameSystemExists := Fact.out
  have hCut : TubeModelGeometry.CutoffCoordinateBounds := Fact.out
  have hFA : TubeModelGeometry.AdaptedChartFrameProperties := Fact.out
  have hLF : LinkedWithEqualValuesIsEquivalence := Fact.out
  refine ⟨chartsLinkedOnOverlap_filling_filling 𝔞 hPt hCa hframes hCut hFA hLF hU, chartsLinkedOnOverlap_filling_expChart 𝔞 hPt hCa hCut hLF hU, ?_, ?_, ?_⟩
  · exact chartsLinkedOnOverlap_filling_of_factors_piecePoint 𝔞 hPt hPiA hU .centralPiece .middle (fun v hv => ⟨hv.1, fun _ => hv⟩) (fun _ => rfl)
  · exact chartsLinkedOnOverlap_filling_of_factors_piecePoint 𝔞 hPt hPiA hU .firstSidePiece .firstEnd (fun v hv => ⟨hv, fun h => by cases h⟩) (fun _ => rfl)
  · exact chartsLinkedOnOverlap_filling_of_factors_piecePoint 𝔞 hPt hPiA hU .secondSidePiece .secondEnd (fun v hv => ⟨hv, fun h => by cases h⟩) (fun _ => rfl)

instance instFactFillingChartLinked
    [Fact SameImageCriteria] [Fact ExtendedCoverMapProperties] [Fact FrameCarryingLaws] [Fact ChartFrameSystemExists] [Fact TubeModelGeometry.CutoffCoordinateBounds] [Fact TubeModelGeometry.AdaptedChartFrameProperties]
    [Fact LinkedWithEqualValuesIsEquivalence] : Fact FillingChartLinked := ⟨chartsLinkedOnOverlap_filling_all⟩

end MonopoleEquations
