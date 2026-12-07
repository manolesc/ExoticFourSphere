import MonopoleEquations.QuotientGluingModel.FibrePushAndNeckRegions
import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
import FourManifoldQuotient.CellHolonomy.CodimTwoHolonomyExtensionStatement

open scoped Manifold ContDiff ContinuousMap Topology
open Set Filter FourManifoldQuotient

namespace MonopoleEquations.FourSphereFilling

open MonopoleEquations.BubbleGluing

theorem nonempty_homotopyEquiv_fourSphere_of_simplyConnected [Fact AlternatingRankSumFour] [Fact FourManifoldQuotient.QuotientFillingAlternatingRankSum] [Fact FourManifoldQuotient.HomotopyEquivFourSphereOfAlternatingRankSumTwo] {g : GluingData} (hg : g.IsAdmissible)
    {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X]
    (M : QuotientModel g C X) {A : Matrix (Fin 2) (Fin 2) ℤ} {Sg : Type} [TopologicalSpace Sg]
    [ChartedSpace RealFourSpace Sg] [ClosedFourManifold Sg] (Fl : QuotientFilling M.tubularInvolution A Sg) [SimplyConnectedSpace Sg] :
    Nonempty (Sg ≃ₕ FourSphere) := by
  have h4 : HasAlternatingRankSum X (2 * 2) := (Fact.out : AlternatingRankSumFour) g hg C X M
  have h2 := (Fact.out : FourManifoldQuotient.QuotientFillingAlternatingRankSum).2 X M.tubularInvolution A Sg Fl 2 h4
  exact (Fact.out : FourManifoldQuotient.HomotopyEquivFourSphereOfAlternatingRankSumTwo) Sg (((Fact.out : FourManifoldQuotient.QuotientFillingAlternatingRankSum).1 Sg).2 2 h2)

end MonopoleEquations.FourSphereFilling

namespace MonopoleEquations.BubbleGluing

theorem existsFillingHomotopyFourSphere_holds [Fact ExistsQuotientModel] [Fact MeridianGeneratesOfUnimodularFilling] [Fact AlternatingRankSumFour] [Fact FourManifoldQuotient.QuotientFillingExists]
    [Fact FourManifoldQuotient.FillingSimplyConnected] [Fact FourManifoldQuotient.QuotientFillingAlternatingRankSum] [Fact FourManifoldQuotient.HomotopyEquivFourSphereOfAlternatingRankSumTwo] : ExistsFillingHomotopyFourSphere := by
  intro g hg C
  obtain ⟨X, i1, i2, i3, _, ⟨M⟩⟩ := (Fact.out : ExistsQuotientModel) g hg C
  refine ⟨X, i1, i2, i3, M, fun A hA hp => ?_⟩
  obtain ⟨Sg, j1, j2, j3, j4, ⟨Fl⟩⟩ := (Fact.out : FourManifoldQuotient.QuotientFillingExists) X M.tubularInvolution A hA
  refine ⟨Sg, j1, j2, j3, j4, ⟨Fl⟩, ?_⟩
  obtain ⟨hT, hM⟩ := (Fact.out : MeridianGeneratesOfUnimodularFilling) g hg C X M A Sg Fl hA hp
  have := ChartedSpace.locallyPathConnectedSpace RealFourSpace Sg
  have hsc := ((Fact.out : FourManifoldQuotient.FillingSimplyConnected) Sg Fl.solidTorusMap hT hM).1
  exact MonopoleEquations.FourSphereFilling.nonempty_homotopyEquiv_fourSphere_of_simplyConnected hg M Fl

instance instFactExistsFillingHomotopyFourSphere
    [Fact ExistsQuotientModel] [Fact MeridianGeneratesOfUnimodularFilling] [Fact AlternatingRankSumFour] [Fact FourManifoldQuotient.QuotientFillingExists] [Fact FourManifoldQuotient.FillingSimplyConnected]
    [Fact FourManifoldQuotient.QuotientFillingAlternatingRankSum] [Fact FourManifoldQuotient.HomotopyEquivFourSphereOfAlternatingRankSumTwo] : Fact ExistsFillingHomotopyFourSphere := ⟨existsFillingHomotopyFourSphere_holds⟩

end MonopoleEquations.BubbleGluing
