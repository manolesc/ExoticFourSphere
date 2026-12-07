import MonopoleEquations.ThinTubeGluing.GlobalGaugeTransformFarZone
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RealizationUniqueness
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ}
  {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} {R : ℝ} {yy : Fin 4 → ℝ} {H H' : RealFourSpace → GaugeAmbientAlgebra 2 2} {c₀ c₀' : Configuration 𝒜 2 2 RepresentationSpace}
  {V : X → Set X} {A : X → Fin 𝒜.numCharts} {F : X → X → GaugeAmbientAlgebra 2 2}

theorem exists_pullbackGauge_globalGaugeTransformation_eq [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀')
    (hG : ∀ p, LocalGaugeEquivalence T R H H' c₀ c₀' p (V p) (A p) (F p)) {η : X → X → IneffectiveKernel}
    (hη1 : ∀ i, ∀ p ∈ V i, ∀ᶠ q in 𝓝 p, η i q = η i p)
    (hη : ∀ i j, ∀ p ∈ V i ∩ V j, kernelComparison B A F i j p * η j p = η i p) :
    ∃ γ ∈ ineffectiveKernel, ∀ x ∈ tube ρ, T.pullbackGauge (globalGaugeTransformation B A F η) x = γ * H' x * star (H x) := by
  have hd : B.HasDiagonalTransitions := h.standard.admissible.hasDiagonalTransitions
  have hadm : 𝒜.IsAdmissible := atlasPropertiesHold_proof 𝒜
  have spec := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hd
  have ops := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hd
  have hgauge := globalGaugeTransformation_isGaugeTransformation h hG hη1 hη
  have hGu : ∀ x ∈ tube ρ, tubeGaugeMap H H' x ∈ unitary (GaugeAmbientAlgebra 2 2) := fun x hx =>
    unitary_mul_mem (h.second_isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary x hx) (star_mem_unitary (h.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary x hx))
  have key : ∀ x ∈ tube ρ, T.pullbackGauge (globalGaugeTransformation B A F η) x * star (tubeGaugeMap H H' x) ∈ ineffectiveKernel := by
    intro x hx
    set q := T.coveringMap x
    set b := 𝒜.chartIndex q
    have hb : q ∈ (𝒜.chart b).source := hadm.mem_chart_chartIndex_source q
    obtain ⟨k, W, hk, hxW⟩ := spec.1 b x ⟨hx, hb⟩
    have hpg := ((spec.2 b W k hk).2 x hxW _ (𝒜.chart b).open_source hb).2.2.2.2.1 _ hgauge
    have hrel := (hG q).mul_star_conj_mem_of_lift q (hG q).mem x hx rfl b W k hk hxW
    have hKu := (mem_unitary_components_of_mem_unitary (hk.transition.mem_unitary x hxW)).2
    have hMu : star (k x).2.2 * tubeGaugeMap H H' x * (k x).2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) :=
      unitary_mul_mem (unitary_mul_mem (star_mem_unitary hKu) (hGu x hx)) hKu
    set M := star (k x).2.2 * tubeGaugeMap H H' x * (k x).2.2
    set γ₁ := transportGauge B b (A q) q (F q q) * star M
    have htr : transportGauge B b (A q) q (F q q) = γ₁ * M := by rw [mul_assoc, unitary_star_mul_self hMu, mul_one]
    have hc : (star (η q q).1 * γ₁) ∈ ineffectiveKernel := mul_mem_ineffectiveKernel (star_mem_ineffectiveKernel (η q q).2) hrel
    rw [hpg, globalGaugeTransformation_chart_apply η hb, htr]
    have : (k x).2.2 * (star (η q q).1 * (γ₁ * M)) * star (k x).2.2 =
        (star (η q q).1 * γ₁) * tubeGaugeMap H H' x := by
      calc (k x).2.2 * (star (η q q).1 * (γ₁ * M)) * star (k x).2.2
          = (k x).2.2 * ((star (η q q).1 * γ₁) * M) * star (k x).2.2 := by rw [← mul_assoc (star (η q q).1)]
        _ = (star (η q q).1 * γ₁) * ((k x).2.2 * M * star (k x).2.2) := by
            rw [← mul_assoc (k x).2.2 (star (η q q).1 * γ₁), ← mul_comm_of_mem_ineffectiveKernel hc (k x).2.2]; simp only [mul_assoc]
        _ = (star (η q q).1 * γ₁) * tubeGaugeMap H H' x := by
            simp only [M, mul_assoc]; rw [mul_star_mul_cancel_left_of_mem_unitary hKu, unitary_mul_star_self hKu, mul_one]
    rw [this, mul_assoc, unitary_mul_star_self (hGu x hx), mul_one]
    exact hc
  have hcont : ContinuousOn (fun x => T.pullbackGauge (globalGaugeTransformation B A F η) x * star (tubeGaugeMap H H' x)) (tube ρ) := by
    have h1 := (ops.2.2.2.1 _ hgauge).1.contDiffOn.continuousOn
    have h2 : ContinuousOn (tubeGaugeMap H H') (tube ρ) :=
      (h.second_isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.contDiffOn.continuousOn).mul (h.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.contDiffOn.continuousOn.star)
    exact h1.mul h2.star
  have hconv := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).2
  have hfin : Finite ineffectiveKernel := ineffectiveKernel_spec.1.to_subtype
  have hdisc : IsDiscrete ineffectiveKernel := ⟨inferInstance⟩
  by_cases hne : (tube ρ).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨_, key x₀ hx₀, fun x hx => ?_⟩
    have e := hconv.isPreconnected.constant_of_mapsTo hdisc hcont (fun x hx => key x hx) hx hx₀
    calc T.pullbackGauge (globalGaugeTransformation B A F η) x = T.pullbackGauge (globalGaugeTransformation B A F η) x * star (tubeGaugeMap H H' x) * tubeGaugeMap H H' x := by
          rw [mul_assoc, unitary_star_mul_self (hGu x hx), mul_one]
      _ = _ := by rw [e]; simp only [tubeGaugeMap, mul_assoc]
  · exact ⟨1, one_mem_ineffectiveKernel, fun x hx => absurd ⟨x, hx⟩ hne⟩

end
end RealizationUniqueness

open RealizationUniqueness in
theorem realizationsGaugeEquivalent_holds [Fact LocallyConstantCocycleIsCoboundary] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] : RealizationsGaugeEquivalent := by
  intro δ₀ n hT X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hsc hstd R _ hRρ yy _ H c₀ H' c₀' hr hr'
  have h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀' := ⟨hT, hstd, hRρ, hr, hr'⟩
  choose V A F hG using exists_localGaugeEquivalence h
  obtain ⟨η, hη1, hη⟩ := exists_locallyConstant_coboundary_kernelComparison (B := B) h hG
  exact ⟨globalGaugeTransformation B A F η, globalGaugeTransformation_isGaugeTransformation h hG hη1 hη, fun a y hy => gaugeTransform_globalGaugeTransformation_eq_on_farZone h hG hη1 hη hy, exists_pullbackGauge_globalGaugeTransformation_eq h hG hη1 hη⟩

instance instFactUniquenessOfRealization
    [Fact LocallyConstantCocycleIsCoboundary] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] : Fact RealizationsGaugeEquivalent :=
  ⟨realizationsGaugeEquivalent_holds⟩

end MonopoleEquations
