import MonopoleEquations.ThinTubeGluing.UnitaryDeviationRemoval
import MonopoleEquations.ThinTubeGluing.FarZoneSeedEquivalence
import MonopoleEquations.ThinTubeGluing.DeckGaugeJetBound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem realizesTypeOfCloseToModel_holds [Fact GlobalUnitaryGaugePatching] [Fact RotatingSeedSliceProperties] [Fact NormalizedOneAddIsGaugeChart] [Fact LocallyConstantCocycleIsCoboundary] [Fact SeedCompatibleOnTube] [Fact TubeChartPullbackViaAnyLift]
    [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] [Fact RotatingSeedProperties] : RealizesTypeOfCloseToModel := by
  intro δ₀ n hT
  obtain ⟨δ₅, hδ₅, hδ₅₀, Hm⟩ := UnitarizingGaugeMap.exists_deckGauge_to_seed_with_jet_bound hT
  refine ⟨δ₅, hδ₅, ?_⟩
  intro R₁ R₂ e y δ R zU hδ hM k J θ' hJ hθ'
  obtain ⟨θ, hθ, H2⟩ := Hm R₁ R₂ e y δ R zU hδ hM k J θ' hJ hθ'
  refine ⟨θ, hθ, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hStd hJρ hmesh c G δc hδc hc hN hG hjet
  have hR : 6 ≤ R := by linarith [hM.radius_bounds.1, hM.radius_bounds.2.1, hM.radius_bounds.2.2]
  have hTop := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hStd.admissible.hasDiagonalTransitions
  have hOo : IsOpen (T.farZone (R - 2)) := isOpen_lt continuous_const hTop.2.2.1
  have hOΩ : T.farZone (R - 2) ⊆ Ω := fun p hp => hStd.farZone_one_subset (show 1 < T.radius p from by
    have : R - 2 < T.radius p := hp
    linarith)
  obtain ⟨c₀, hfar, huni, hpr⟩ := UnitaryDeviationRemoval.exists_isLocallySeedEquivalent_isUnitaryGaugeOver hT S Ω hStd.admissible c (T.farZone (R - 2)) hc hOo hOΩ
    (hδc.trans hδ₅₀) hN
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := UnitaryDeviationRemoval.pullbackConfig_nearSeedOrbit_of_farZone hT T hStd hM.type_mem_typical (by linarith) hc hfar hpr
    (hδc.trans hδ₅₀) hN
  obtain ⟨H, hH1, hH2, hH3⟩ := H2 L ρ (T.pullbackConfig c) (T.pullbackConfig c₀) G hJρ hmesh h1 h2
    (fun x hx hs => (h3 x hx hs).trans_le hδc) h4 h5 h6 hG hjet
  have hsub : T.farZone (R - 1) ⊆ T.farZone (R - 2) := fun p (hp : R - 1 < T.radius p) => show R - 2 < T.radius p by linarith
  refine ⟨H, c₀, ⟨hH1, UnitaryDeviationRemoval.isLocallySeedEquivalent_mono hfar (isOpen_lt continuous_const hTop.2.2.1) hsub, ?_⟩,
    UnitaryDeviationRemoval.isUnitaryGaugeOver_mono huni hsub, hH3⟩
  intro x hx hs
  exact hH2 x hx (by simpa using hs)

instance instFactRealizesTypeOfCloseToModel
    [Fact GlobalUnitaryGaugePatching] [Fact RotatingSeedSliceProperties] [Fact NormalizedOneAddIsGaugeChart] [Fact LocallyConstantCocycleIsCoboundary] [Fact SeedCompatibleOnTube] [Fact TubeChartPullbackViaAnyLift]
    [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] [Fact RotatingSeedProperties] : Fact RealizesTypeOfCloseToModel :=
  ⟨realizesTypeOfCloseToModel_holds⟩

end MonopoleEquations
