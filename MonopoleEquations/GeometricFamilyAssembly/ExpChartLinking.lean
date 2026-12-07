import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient BubbleGluing
namespace ExpChartLinking

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rcases z with ⟨a, b⟩
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem isInvertible_of_norm_comp_apply_eq {A B C : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, ‖(A ∘L B ∘L C) v‖ = ‖v‖) : C.IsInvertible := by
  have hinj : Function.Injective C := by
    intro v w hvw
    have h1 : (A ∘L B ∘L C) (v - w) = 0 := by simp [hvw]
    have := h (v - w)
    rw [h1, norm_zero] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)
  refine ⟨(LinearEquiv.ofInjectiveEndo C.toLinearMap hinj).toContinuousLinearEquiv, ?_⟩
  ext v; rfl

theorem eventually_isInvertible_of_carriesFrameFunctionAt {e e' : Frame} {f f' : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {sg : ℝ} {x : RealFourSpace}
    (h : CarriesFrameFunctionAt e e' f f' φ sg x) : ∀ᶠ y in 𝓝 x, (e y).IsInvertible :=
  h.2.mono fun y hy => isInvertible_of_norm_comp_apply_eq (A := Frame.coframe e' (φ y)) (B := fderiv ℝ φ y) (C := e y) hy.1.1

theorem carriesFrameFunctionAt_const_of_zero {e e' : Frame} {φ : RealFourSpace → RealFourSpace} {sg : ℝ} {x : RealFourSpace} (k : ℝ)
    (h : CarriesFrameFunctionAt e e' 0 0 φ sg x) : CarriesFrameFunctionAt e e' (fun _ => k) (fun _ => k) φ sg x :=
  ⟨h.1, h.2.mono fun _ hy => ⟨hy.1, hy.2.1, rfl⟩⟩

theorem hasExtendedCoverCoords_middle {g : GluingData} {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasExtendedCoverCoords y a) : a.2 ∈ g.middleDomain ∧ ∃ b, a.1 = (.middle, b) := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h | h
  · exact ⟨true, h.1⟩
  · exact ⟨false, h.1⟩

theorem pieceDomain_bool_eq (g : GluingData) (i : GluingPiece) (b b' : Bool) : g.pieceDomain (i, b) = g.pieceDomain (i, b') := by
  cases i <;> rfl

section
variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ} (𝔞 : AssemblyData c C₁ C₀ C R η)

def MemChartDomainOrProngImage (x : RealFourSpace) : Prop := x ∈ 𝔞.collarGeometry.chartDomain ∨ ∃ y ∈ prongChartDomain, TubeModelGeometry.evenCoordsToComplex y ≠ 0 ∧ x = 𝔞.extendedCollar.collarChart y

theorem expChart_sameImage_iff_isDeckOrFoldRelated (hPt : SameImageCriteria) (hU : ModelFrameRegionProperties c 𝔞.gluingData) {x : RealFourSpace} (hx : MemChartDomainOrProngImage 𝔞 x) :
    expChart x ∈ 𝔞.gluingData.extendedCoverDomain ∧ 𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.extendedCoverMap (expChart x)) ≠ 𝔞.quotientModel.extendedCoverMap (expChart x) ∧ ∀ x', expChart x' ∈ 𝔞.gluingData.extendedCoverDomain →
      (IsDeckOrFoldRelated 𝔞.gluingData x x' → 𝔞.expChartPoint x = 𝔞.expChartPoint x') ∧
      (𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.extendedCoverMap (expChart x')) ≠ 𝔞.quotientModel.extendedCoverMap (expChart x') → 𝔞.expChartPoint x = 𝔞.expChartPoint x' → IsDeckOrFoldRelated 𝔞.gluingData x x') :=
  (hPt c C₁ C₀ C R η 𝔞 hU).2.2.1 x hx

theorem extendedCoverMap_eq_pieceMap_of_hasExtendedCoverCoords (hPiA : ExtendedCoverMapProperties) {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : 𝔞.gluingData.HasExtendedCoverCoords y a) : 𝔞.quotientModel.extendedCoverMap y = 𝔞.quotientModel.pieceMap a.1 a.2 :=
  (hPiA 𝔞.gluingData 𝔞.isAdmissible 𝔞.extendedCollar.collar 𝔞.modelSpace 𝔞.quotientModel).2.1 y a h

theorem quotient_pieceMap_middle_eq_piecePoint {w : ComplexTwoSpace} (hw : w ∈ 𝔞.gluingData.middleDomain) (b : Bool)
    (hne : 𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.pieceMap (.middle, b) w) ≠ 𝔞.quotientModel.pieceMap (.middle, b) w) :
    𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap (.middle, b) w) = 𝔞.piecePoint .middle w := by
  cases b
  · have hτ : 𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.pieceMap (.middle, false) w) = 𝔞.quotientModel.pieceMap (.middle, true) w := 𝔞.quotientModel.involution_pieceMap (.middle, false) w hw
    have hy : 𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.pieceMap (.middle, true) w) ≠ 𝔞.quotientModel.pieceMap (.middle, true) w := by
      rw [← hτ, 𝔞.quotientModel.tubularInvolution.involution_involution]; exact fun h => hne h.symm
    exact (𝔞.quotientFilling.quotientMap_eq_iff _ _ hne hy).2 (Or.inr hτ.symm)
  · rfl

theorem mem_modelFrameRegion_of_expChartPoint_eq_piecePoint (hPt : SameImageCriteria) (hPiA : ExtendedCoverMapProperties) (hU : ModelFrameRegionProperties c 𝔞.gluingData) {x : RealFourSpace} (hx : MemChartDomainOrProngImage 𝔞 x) {a : LabeledPiece × ComplexTwoSpace}
    (ha : 𝔞.gluingData.HasExtendedCoverCoords (expChart x) a) (i : GluingPiece) {w : ComplexTwoSpace} (hw : w ∈ 𝔞.gluingData.pieceDomain (i, true))
    (hM : i = .middle → w ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)) (heq : 𝔞.expChartPoint x = 𝔞.piecePoint i w) : a.2 ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5) := by
  obtain ⟨_, _, hR3, _, hall⟩ := (hPt c C₁ C₀ C R η 𝔞 hU).1 ((i, true), w) hw hM
  have hsw := (hPt c C₁ C₀ C R η 𝔞 hU).2.1
  have hpi := extendedCoverMap_eq_pieceMap_of_hasExtendedCoverCoords 𝔞 hPiA ha
  have hne := (expChart_sameImage_iff_isDeckOrFoldRelated 𝔞 hPt hU hx).2.1
  rw [hpi] at hne
  have hq : 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap a.1 a.2) = 𝔞.piecePoint i w := by
    rw [← heq]; unfold AssemblyData.expChartPoint; rw [hpi]
  obtain ⟨b, hb⟩ := hall _ hne hq
  obtain ⟨hMt, b0, hb0⟩ := hasExtendedCoverCoords_middle ha
  have ha2 : a.2 ∈ 𝔞.gluingData.pieceDomain a.1 := by rw [hb0]; exact hMt
  have hwb : w ∈ 𝔞.gluingData.pieceDomain (i, b) := by rw [pieceDomain_bool_eq 𝔞.gluingData i b true]; exact hw
  have hR : 𝔞.gluingData.RelAfterSectors (a.1, a.2) ((i, b), w) := (𝔞.quotientModel.isQuotientPresentation.eq_iff_rel a.1 (i, b) a.2 ha2 w hwb).1 hb
  have hR' := 𝔞.quotientModel.isEtaleEquivalence.symm _ _ hR
  cases b
  · exact hR3 (swapLabel a.1, a.2) (hsw _ _ hR') (by simp [hb0, swapLabel])
  · exact hR3 _ hR' (by simp [hb0])

theorem linkedWithEqualValues_expChart_centralPiece (hPt : SameImageCriteria) (hPiA : ExtendedCoverMapProperties) (hCa : FrameCarryingLaws) (hPP : ParameterBoundsHold) (hU : ModelFrameRegionProperties c 𝔞.gluingData)
    {u : RealFourSpace} (hu : u ∈ 𝔞.collarGeometry.chartDomain) {a : LabeledPiece × ComplexTwoSpace} (ha : 𝔞.gluingData.HasExtendedCoverCoords (expChart u) a) (haM : a.2 ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)) :
    𝔞.LinkedWithEqualValues .expChart u .centralPiece (complexPairToRealFourSpace a.2) ∧ 𝔞.chartMap .centralPiece (complexPairToRealFourSpace a.2) = 𝔞.expChartPoint u := by
  obtain ⟨D, p, hp, φ, sg, htub, hraw, hφ, hev, hcar⟩ := 𝔞.collarGeometry.exists_deepLocus_carry_of_mem u hu a ha haM
  have hL : 0 ≤ 𝔞.gluingData.depth := by have := (hPP 𝔞.gluingData 𝔞.isAdmissible).depth_ge; linarith
  have hreg : tubeChart c.parameters D p ∈ c.potentialDomain (scaleParameter c 𝔞.gluingData.depth) := by
    rw [htub]
    refine 𝔞.gluedFrameData.mem_potentialDomain_of_isShallow _ haM.1 ?_
    obtain ⟨h1, h2⟩ := haM.2.1
    exact ⟨h1.trans (by linarith), h2.trans (by linarith)⟩
  obtain ⟨_, hmdl⟩ := 𝔞.gluedFrameData.carries_tubeModel_of_deep D p hp hreg (Or.inl hraw)
  have hinv : ∀ᶠ y in 𝓝 (φ u), (potentialFrame (c.tubeModelPotential (scaleParameter c 𝔞.gluingData.depth) D ∘ realFourSpaceToComplexPair) y).IsInvertible := by
    rw [hφ]; exact eventually_isInvertible_of_carriesFrameFunctionAt hmdl
  have hcomp : ∀ s, CarriesFrameFunctionAt (𝔞.collarGeometry.frame s) 𝔞.frame (𝔞.collarGeometry.potential s) 𝔞.scalarFunction (realMapOfComplexPairMap (tubeChart c.parameters D) ∘ φ) (sg * 1) u := by
    intro s
    have h2 := hmdl
    rw [← hφ] at h2
    exact hCa.carries_comp hinv (hcar s).1 h2
  have hev2 : 𝔞.chartMap .centralPiece ∘ (realMapOfComplexPairMap (tubeChart c.parameters D) ∘ φ) =ᶠ[𝓝 u] 𝔞.expChartPoint := by
    filter_upwards [hev, 𝔞.collarGeometry.isOpen_chartDomain.mem_nhds hu] with y hy hyU
    obtain ⟨hMt, b, hb⟩ := hasExtendedCoverCoords_middle hy
    have hpi := extendedCoverMap_eq_pieceMap_of_hasExtendedCoverCoords 𝔞 hPiA hy
    have hne := (expChart_sameImage_iff_isDeckOrFoldRelated 𝔞 hPt hU (Or.inl hyU)).2.1
    rw [hpi] at hne
    dsimp only at hb hMt hne hpi
    show 𝔞.piecePoint .middle (realFourSpaceToComplexPair (complexPairToRealFourSpace (tubeChart c.parameters D (realFourSpaceToComplexPair (φ y))))) = 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.extendedCoverMap (expChart y))
    rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, hpi, hb]
    rw [hb] at hne
    exact (quotient_pieceMap_middle_eq_piecePoint 𝔞 hMt b hne).symm
  obtain ⟨hlink, hf⟩ := hCa.link_of_carries 𝔞.complementImageClosedBall (p := 𝔞.expChartPoint) (p' := 𝔞.chartMap .centralPiece) (e := 𝔞.collarGeometry.frame) (e' := fun _ => 𝔞.frame)
    (f := 𝔞.collarGeometry.potential) (f' := fun _ => 𝔞.scalarFunction) (fun s => ⟨sg * 1, hcomp s⟩) hev2
  have hφu : (realMapOfComplexPairMap (tubeChart c.parameters D) ∘ φ) u = complexPairToRealFourSpace a.2 := by
    show complexPairToRealFourSpace (tubeChart c.parameters D (realFourSpaceToComplexPair (φ u))) = complexPairToRealFourSpace a.2
    rw [hφ, realFourSpaceToComplexPair_complexPairToRealFourSpace, htub]
  rw [hφu] at hlink hf
  refine ⟨⟨hlink, rfl, fun s => ⟨hf s, (hcar s).2.1, (hcar s).2.2⟩⟩, ?_⟩
  have h0 : 𝔞.chartMap .centralPiece ((realMapOfComplexPairMap (tubeChart c.parameters D) ∘ φ) u) = 𝔞.expChartPoint u := hev2.self_of_nhds
  rwa [hφu] at h0

theorem linkedWithEqualValues_expChart_of_expChartPoint_eq (hPt : SameImageCriteria) (hCa : FrameCarryingLaws) (hU : ModelFrameRegionProperties c 𝔞.gluingData) {u v : RealFourSpace} (hu : u ∈ 𝔞.collarGeometry.chartDomain)
    (hv : v ∈ 𝔞.collarGeometry.chartDomain) (h : 𝔞.expChartPoint u = 𝔞.expChartPoint v) : 𝔞.LinkedWithEqualValues .expChart u .expChart v := by
  have h3u := expChart_sameImage_iff_isDeckOrFoldRelated 𝔞 hPt hU (Or.inl hu)
  have h3v := expChart_sameImage_iff_isDeckOrFoldRelated 𝔞 hPt hU (Or.inl hv)
  have hrel : IsDeckOrFoldRelated 𝔞.gluingData u v := (h3u.2.2 v h3v.1).2 h3v.2.1 h
  obtain ⟨φ, sg, hφ, hevR, hcar⟩ := 𝔞.collarGeometry.exists_carry_of_rel u hu v hv hrel
  have hsm : ContinuousAt φ u := ((hcar 0).1.1.self_of_nhds).continuousAt
  have hevU : ∀ᶠ y in 𝓝 u, φ y ∈ 𝔞.collarGeometry.chartDomain :=
    hsm.preimage_mem_nhds (by rw [hφ]; exact 𝔞.collarGeometry.isOpen_chartDomain.mem_nhds hv)
  have hev : 𝔞.expChartPoint ∘ φ =ᶠ[𝓝 u] 𝔞.expChartPoint := by
    filter_upwards [hevR, hevU, 𝔞.collarGeometry.isOpen_chartDomain.mem_nhds hu] with y hR hy hyu
    exact (((expChart_sameImage_iff_isDeckOrFoldRelated 𝔞 hPt hU (Or.inl hyu)).2.2 (φ y) (expChart_sameImage_iff_isDeckOrFoldRelated 𝔞 hPt hU (Or.inl hy)).1).1 hR).symm
  obtain ⟨hlink, hf⟩ := hCa.link_of_carries 𝔞.complementImageClosedBall (p := 𝔞.expChartPoint) (p' := 𝔞.expChartPoint) (e := 𝔞.collarGeometry.frame) (e' := 𝔞.collarGeometry.frame)
    (f := 𝔞.collarGeometry.potential) (f' := 𝔞.collarGeometry.potential) (fun s => ⟨sg, (hcar s).1⟩) hev
  rw [hφ] at hlink hf
  exact ⟨hlink, rfl, fun s => ⟨hf s, (hcar s).2.1, (hcar s).2.2⟩⟩

theorem linkedAll_expChart_piece (hPt : SameImageCriteria) (hPiA : ExtendedCoverMapProperties) (hCa : FrameCarryingLaws) (hPP : ParameterBoundsHold) (hLF : LinkedWithEqualValuesIsEquivalence) (hMK : PieceChartsLinked)
    (hU : ModelFrameRegionProperties c 𝔞.gluingData) (j : ChartKind) (i : GluingPiece) (hj : j = .centralPiece ∨ j = .firstSidePiece ∨ j = .secondSidePiece)
    (hUj : ∀ v ∈ 𝔞.chartDomain j, realFourSpaceToComplexPair v ∈ 𝔞.gluingData.pieceDomain (i, true) ∧ (i = .middle → realFourSpaceToComplexPair v ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)))
    (hprj : ∀ v, 𝔞.chartMap j v = 𝔞.piecePoint i (realFourSpaceToComplexPair v)) : 𝔞.ChartsLinkedOnOverlap .expChart j := by
  intro u hu v hv huv
  obtain ⟨a, ha, _⟩ := 𝔞.collarGeometry.exists_hasExtendedCoverCoords_depth_gt u hu
  have heq : 𝔞.expChartPoint u = 𝔞.piecePoint i (realFourSpaceToComplexPair v) := by rw [← hprj]; exact huv
  have haM := mem_modelFrameRegion_of_expChartPoint_eq_piecePoint 𝔞 hPt hPiA hU (Or.inl hu) ha i (hUj v hv).1 (hUj v hv).2 heq
  obtain ⟨hL1, hpr⟩ := linkedWithEqualValues_expChart_centralPiece 𝔞 hPt hPiA hCa hPP hU hu ha haM
  have hmem : complexPairToRealFourSpace a.2 ∈ 𝔞.chartDomain .centralPiece := by
    show realFourSpaceToComplexPair (complexPairToRealFourSpace a.2) ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)
    rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact haM
  have hL2 : 𝔞.LinkedWithEqualValues .centralPiece (complexPairToRealFourSpace a.2) j v :=
    hMK c C₁ C₀ C R η 𝔞 hU .centralPiece j (Or.inl rfl) hj (complexPairToRealFourSpace a.2) hmem v hv (hpr.trans huv)
  exact ((hLF c C₁ C₀ C R η 𝔞 hU .expChart u hu).2 .centralPiece (complexPairToRealFourSpace a.2) hmem hL1).2 j v hv hL2
end

end ExpChartLinking

open ExpChartLinking in
theorem expChartLinked [Fact SameImageCriteria] [Fact ExtendedCoverMapProperties] [Fact FrameCarryingLaws] [Fact ParameterBoundsHold] [Fact LinkedWithEqualValuesIsEquivalence] [Fact PieceChartsLinked] :
    ExpChartLinked := by
  intro c C₁ C₀ C R η 𝔞 hU
  have hPt : SameImageCriteria := Fact.out
  have hPiA : ExtendedCoverMapProperties := Fact.out
  have hCa : FrameCarryingLaws := Fact.out
  have hPP : ParameterBoundsHold := Fact.out
  have hLF : LinkedWithEqualValuesIsEquivalence := Fact.out
  have hMK : PieceChartsLinked := Fact.out
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu v hv h
    exact linkedWithEqualValues_expChart_of_expChartPoint_eq 𝔞 hPt hCa hU hu hv h
  · exact linkedAll_expChart_piece 𝔞 hPt hPiA hCa hPP hLF hMK hU .centralPiece .middle (Or.inl rfl)
      (fun v hv => ⟨hv.1, fun _ => hv⟩) (fun _ => rfl)
  · exact linkedAll_expChart_piece 𝔞 hPt hPiA hCa hPP hLF hMK hU .firstSidePiece .firstEnd (Or.inr (Or.inl rfl))
      (fun v hv => ⟨hv, fun h => by cases h⟩) (fun _ => rfl)
  · exact linkedAll_expChart_piece 𝔞 hPt hPiA hCa hPP hLF hMK hU .secondSidePiece .secondEnd (Or.inr (Or.inr rfl))
      (fun v hv => ⟨hv, fun h => by cases h⟩) (fun _ => rfl)

instance instFactExpChartLinked [Fact SameImageCriteria] [Fact ExtendedCoverMapProperties]
    [Fact FrameCarryingLaws] [Fact ParameterBoundsHold] [Fact LinkedWithEqualValuesIsEquivalence] [Fact PieceChartsLinked] : Fact ExpChartLinked :=
  ⟨expChartLinked⟩

end MonopoleEquations
