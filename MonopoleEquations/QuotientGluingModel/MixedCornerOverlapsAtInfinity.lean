import MonopoleEquations.QuotientGluingModel.InfinityCornerDeckSymmetry

open Set Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem mixedCornerOverlapsAtInfinity_holds [Fact BasicCutoffProperties] [Fact IsOrderFourSymmetry] [Fact VerticalTubeEqRescaledChart] [Fact VerticalTubeLocation] [Fact VerticalShearEstimates]
    [Fact HorizontalTubeEstimates] : MixedCornerOverlapsAtInfinity := by
  have hB : BasicCutoffProperties := Fact.out
  filter_upwards [hB.eventually_isSmall (1/100) (by norm_num), (Fact.out : VerticalTubeLocation) (1/100) (by norm_num),
    (Fact.out : VerticalShearEstimates), (Fact.out : HorizontalTubeEstimates) (1/100) (by norm_num)] with k hsm hV hSV hH
  exact MonopoleEquations.InfinityCornerTubeCharts.tubePairOverlapsAtCorners_horizontal_verticalInv ⟨hB, Fact.out, Fact.out, hsm, hV, fun x f hx => (hSV.2 x f hx).1,
    fun p hp => ⟨(hH p hp).1, (hH p hp).2.1, (hH p hp).2.2.1, (hH p hp).2.2.2.1⟩⟩

instance instFactMixedCornerOverlapsAtInfinity
    [Fact BasicCutoffProperties] [Fact IsOrderFourSymmetry] [Fact VerticalTubeEqRescaledChart] [Fact VerticalTubeLocation] [Fact VerticalShearEstimates] [Fact HorizontalTubeEstimates] :
    Fact MixedCornerOverlapsAtInfinity := ⟨mixedCornerOverlapsAtInfinity_holds⟩

end MonopoleEquations.BubbleGluing
