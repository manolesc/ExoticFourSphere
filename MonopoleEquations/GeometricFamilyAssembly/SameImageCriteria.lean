import MonopoleEquations.GeometricFamilyAssembly.SolidTorusFilling
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Filter
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace BubbleGluing
open BranchedCoverQuotientCharts

theorem sameImageCriteria_holds [Fact ExtendedCoverMapProperties] [Fact ExtendedCoverCoordsPropertiesHold] [Fact GluingClassesFiniteAndGenerated] [Fact TubeModelGeometry.TubeAndFillingCharts] : SameImageCriteria := by
  intro c C₁ C₀ C R η 𝔞 hum
  have hPi : ExtendedCoverMapProperties := Fact.out
  have hZ : ExtendedCoverCoordsPropertiesHold := Fact.out
  have hMult : GluingClassesFiniteAndGenerated := Fact.out
  have hCh : TubeModelGeometry.TubeAndFillingCharts := Fact.out
  have hg := 𝔞.isAdmissible
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, simplyConnectedFillingMatrix_eq_gluingMatrix⟩
  · intro a ha haM
    have hnf := involution_pieceMap_ne_self 𝔞.collarGeometry 𝔞.quotientModel hPi hMult hg hum a ha haM
    have hU : a.2 ∈ 𝔞.gluingData.pieceDomain (a.1.1, true) := by
      rcases a with ⟨⟨i, b⟩, u⟩; cases i <;> exact ha
    have hnfT := involution_pieceMap_ne_self 𝔞.collarGeometry 𝔞.quotientModel hPi hMult hg hum ((a.1.1, true), a.2) hU haM
    refine ⟨hnf, quotientMap_pieceMap_eq_quotientMap_pieceMap_true 𝔞.quotientModel 𝔞.quotientFilling a ha hnfT, mem_modelFrameRegion_of_relAfterSectors hMult hg hum a haM,
      encard_quotientMap_fiber_pieceMap_le_sixteen 𝔞.quotientModel 𝔞.quotientFilling hMult hg a.1.1 a.2 hU hnfT, ?_⟩
    intro y hy hq
    rcases eq_or_eq_involution_of_quotientMap_eq 𝔞.quotientModel 𝔞.quotientFilling _ _ hnfT hy hq with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h.trans (involution_pieceMap_true 𝔞.quotientModel _ _ hU)⟩
  · intro a b hab
    have ha := 𝔞.quotientModel.isEtaleEquivalence.mem_of_rel a b hab
    have h := (𝔞.quotientModel.isQuotientPresentation.eq_iff_rel _ _ _ ha.1 _ ha.2).2 hab
    have h' := congrArg 𝔞.quotientModel.tubularInvolution.involution h
    rw [𝔞.quotientModel.involution_pieceMap _ _ ha.1, 𝔞.quotientModel.involution_pieceMap _ _ ha.2] at h'
    exact (𝔞.quotientModel.isQuotientPresentation.eq_iff_rel _ _ _ (by rw [pieceDomain_swapLabel]; exact ha.1) _ (by rw [pieceDomain_swapLabel]; exact ha.2)).1 h'
  · intro x hx
    exact quotientMap_extendedCoverMap_eq_iff_isDeckOrFoldRelated 𝔞.collarGeometry 𝔞.quotientModel 𝔞.quotientFilling hPi hZ hg x hx
  · intro y hy y' hy'
    exact isDeckOrFoldRelated_collarChart_iff 𝔞.extendedCollar hy hy'
  · intro y hy
    exact tube_adaptedChartMap_eq_extendedCoverMap 𝔞.extendedCollar 𝔞.quotientModel hPi hg y hy
  · intro w hw hw' y h
    exact solidTorusMap_fillingChartMap_eq_of_fillingGluingMap_eq 𝔞.extendedCollar 𝔞.quotientModel 𝔞.quotientFilling hPi hCh hg w hw hw' y h
  · intro y hy
    exact exists_fillingChartMap_eq_branchedCoverMap hCh y hy

instance instFactSameImageCriteria [Fact ExtendedCoverMapProperties] [Fact ExtendedCoverCoordsPropertiesHold] [Fact GluingClassesFiniteAndGenerated]
    [Fact TubeModelGeometry.TubeAndFillingCharts] : Fact SameImageCriteria := ⟨sameImageCriteria_holds⟩

end BubbleGluing
end MonopoleEquations
