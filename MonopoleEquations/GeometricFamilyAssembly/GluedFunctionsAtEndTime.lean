import MonopoleEquations.GeometricFamilyAssembly.HalfTubeChartGluing
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace GluedFunctionsCentralRegion
open BubbleGluing HalfTubeChartGluing

lemma halfPuncturedTubeDomain_mono {a b : ℝ} (h : a ≤ b) : TubeModelGeometry.halfPuncturedTubeDomain a ⊆ TubeModelGeometry.halfPuncturedTubeDomain b :=
  fun _ hy => ⟨hy.1, lt_of_lt_of_le hy.2.1 h, hy.2.2⟩

lemma gluedFunctions_centralRegion_at_one {c : ConstantChoice} {C₁ C₀ C R η : ℝ} (𝔞 : AssemblyData c C₁ C₀ C R η) (f τ ζ : ℝ → 𝔞.filledSpace → ℝ) (ρ : 𝔞.filledSpace → ℝ)
    (hfns : 𝔞.IsGluedFunctions f τ ζ ρ) {u : RealFourSpace} (hu : u ∈ TubeModelGeometry.fillingDomain) :
    f 1 (𝔞.chartMap .centralRegion u) = 𝔞.collarGeometry.prongPotential 1 ∧ τ 1 (𝔞.chartMap .centralRegion u) = 𝔞.collarGeometry.prongLevel ∧ ρ (𝔞.chartMap .centralRegion u) = 0 := by
  obtain ⟨e1, e2⟩ := hfns.comp_chartMap_eq .centralRegion u hu
  obtain ⟨ef, eτ, -⟩ := e2 1
  exact ⟨ef, eτ, e1⟩

end GluedFunctionsCentralRegion

open BubbleGluing HalfTubeChartGluing GluedFunctionsCentralRegion in
theorem assemblyAtEndTime [Fact ChartFrameSystemExists] [Fact SameImageCriteria] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact FrameCarryingLaws] [Fact TubeModelGeometry.TubeAndFillingCharts]
    [Fact TubeModelGeometry.CutoffCoordinateBounds] [Fact TubeModelGeometry.AdaptedChartFrameProperties] [Fact TubeModelGeometry.ExistsTubeChartOfHalfTube] : HasThinTubeEndOfCollarEnd := by
  intro c C₁ C₀ C R η 𝔞 hU F f τ ζ ρ hF _ hfns θ E hθ hR _ _ 𝒜 B S C' v hReal hSf hSρ hSτ hAdm hW1
  have hθ' : 0 < θ / 20 := by positivity
  have hN := twenty_le_innerRadius_and_thirty_le_outerRadius E hθ'
  have hbig := E.radii_large
  have hsmall := E.prong_params_small
  have hinv : (θ / 20)⁻¹ = 20 * θ⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hR1 : 20 * θ⁻¹ + 20 ≤ E.innerRadius := by rw [← hinv]; exact hbig.1
  have hti := inv_pos.2 hθ
  obtain ⟨hl, -, he, -⟩ := 𝔞.collarGeometry.parameter_bounds 1
  have hW0 : 0 < 𝔞.collarGeometry.weight 1 := (𝔞.collarGeometry.weight_bounds 1 ⟨zero_le_one, le_rfl⟩).1
  have htm := 𝔞.collarGeometry.startTime_zero_eq_and_le_neg_four.2
  have HT := halfTube_expChartPoint_chart 𝔞 E hU F hF hθ'
  obtain ⟨L, T, harea, hmesh, himg, hpts⟩ := (Fact.out (p := TubeModelGeometry.ExistsTubeChartOfHalfTube)) F 𝔞.complementImageClosedBall
    (fun s => (S s).metric) 1 (-1) (𝔞.collarGeometry.prongLength 1) (𝔞.collarGeometry.prongEpsilon 1) E.outerRadius (𝔞.expChartPoint ∘ E.chart) (𝔞.chartMap .centralRegion) hReal
    ⟨zero_le_one, le_rfl⟩ (Or.inr rfl) hl he (by linarith) HT (E.innerRadius + 2) (by linarith) (by linarith)
  have hval := fun y (hy : y ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius) => gluedFunctions_apply_expChartPoint 𝔞 E f τ ζ ρ hfns hθ' hy
  have hcov := mem_image_centralRegion_or_halfTube 𝔞 E hU f τ ζ ρ hfns hθ'
  have hTle2 : ∀ r, r < E.innerRadius + 2 → E.levelProfile r ≤ 2 := fun r h => (E.levelProfile_monotone h.le).trans E.levelProfile_values.2.2.2
  have hTge0 : ∀ r, E.innerRadius ≤ r → 0 ≤ E.levelProfile r := fun r h => E.levelProfile_values.2.2.1.trans (E.levelProfile_monotone h)
  have hf1 : ∀ q, τ 1 q ≤ R + 1 → f 1 q = 𝔞.collarGeometry.prongPotential 1 := by
    intro q hq
    rcases hcov q hq with ⟨u, hu, rfl⟩ | ⟨y, hy, -, rfl⟩
    · exact (gluedFunctions_centralRegion_at_one 𝔞 f τ ζ ρ hfns hu).1
    · exact (hval y hy).1
  have hτc : Continuous (τ 1) := hfns.contMDiff_level.continuous.comp (continuous_const.prodMk continuous_id)
  have hp : π < 63 / 20 := by have := Real.pi_lt_d2; norm_num at this ⊢; linarith
  dsimp only [HasThinTubeEnd]
  refine ⟨L, E.innerRadius + 2, T, ζ 1, 𝔞.collarGeometry.weight 1, 0, v, ⟨?_, ?_, hAdm, ⟨hW0, hW1, ?_⟩, ⟨le_rfl, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · rw [one_div]; linarith
  · have hm : max (𝔞.collarGeometry.prongLength 1) (𝔞.collarGeometry.prongEpsilon 1) ≤ θ / 20 := max_le hsmall.1 hsmall.2.1
    have h1 := mul_lt_mul_of_pos_right hp hθ
    calc L.mesh ≤ 2 * π * max (𝔞.collarGeometry.prongLength 1) (𝔞.collarGeometry.prongEpsilon 1) := hmesh
      _ ≤ 2 * π * (θ / 20) := by gcongr
      _ ≤ θ := by linarith
  · have hpp : π ^ 2 ≤ 15 := by nlinarith [Real.pi_pos]
    have hlw : 𝔞.collarGeometry.prongLength 1 * 𝔞.collarGeometry.prongEpsilon 1 ≤ θ / 20 * 𝔞.collarGeometry.weight 1 := hsmall.2.2.1
    have h1 : π ^ 2 * (θ * 𝔞.collarGeometry.weight 1) ≤ 15 * (θ * 𝔞.collarGeometry.weight 1) :=
      mul_le_mul_of_nonneg_right hpp (mul_pos hθ hW0).le
    have h2 : π ^ 2 * (𝔞.collarGeometry.prongLength 1 * 𝔞.collarGeometry.prongEpsilon 1) ≤ π ^ 2 * (θ / 20 * 𝔞.collarGeometry.weight 1) :=
      mul_le_mul_of_nonneg_left hlw (by positivity)
    rw [harea]
    linarith
  · rw [harea]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hl.le) he.le) (by norm_num)
  · intro p hp
    rw [hSf]
    rw [hSτ] at hp
    have hp' : τ 1 p < R + 1 := by linarith
    filter_upwards [(isOpen_lt hτc continuous_const).mem_nhds hp'] with q hq
    rw [hf1 q (show τ 1 q < R + 1 from hq).le, hf1 p hp'.le]
  · intro x hx
    rw [hSτ]
    rcases hpts x hx with ⟨hs, u, hu, hq⟩ | ⟨y, hy, -, hq, h1, h2⟩
    · rw [← hq, (gluedFunctions_centralRegion_at_one 𝔞 f τ ζ ρ hfns hu).2.1]
      refine ⟨by linarith, fun _ => htm, fun h => ?_⟩
      linarith [hN.1]
    · have hyN : y ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius := halfPuncturedTubeDomain_mono (by linarith) hy
      rw [hq, Function.comp_apply, (hval y hyN).2.1]
      have hry : evenCoordsNorm y < E.innerRadius + 2 := hy.2.1
      refine ⟨hTle2 _ hry, fun h => ?_, fun h => ?_⟩
      · have hle : evenCoordsNorm y ≤ (θ / 20)⁻¹ + 15 := by
          rw [hinv]
          by_cases hs : 1 / 4 ≤ DeckPeriodicTubeSolutions.threeHalvesRadius x
          · have e : evenCoordsNorm y = DeckPeriodicTubeSolutions.threeHalvesRadius x := h1 hs
            rw [one_div] at h
            linarith
          · have e : evenCoordsNorm y < 1 / 4 := h2 (not_le.mp hs)
            linarith
        rw [collarEndProfile_eq_of_nonneg_of_le E (evenCoordsNorm_nonneg y) hle]
        exact htm
      · have e : evenCoordsNorm y = DeckPeriodicTubeSolutions.threeHalvesRadius x := h1 (by linarith)
        exact hTge0 _ (by linarith)
  · intro x hx
    rw [hSρ]
    rcases hpts x hx with ⟨hs, u, hu, hq⟩ | ⟨y, hy, -, hq, h1, h2⟩
    · rw [← hq]
      exact ⟨fun h => by linarith, fun _ => (gluedFunctions_centralRegion_at_one 𝔞 f τ ζ ρ hfns hu).2.2⟩
    · have hyN : y ∈ TubeModelGeometry.halfPuncturedTubeDomain E.outerRadius := halfPuncturedTubeDomain_mono (by linarith) hy
      rw [hq, Function.comp_apply, (hval y hyN).2.2.1, (hval y hyN).2.2.2]
      obtain ⟨-, -, -, -, -, -, hr0, -, -, hz1⟩ := (Fact.out : TubeModelGeometry.CutoffCoordinateBounds).2.1 (TubeModelGeometry.evenCoordsToComplex y)
      refine ⟨fun h => hz1 ?_, fun h => hr0 ?_⟩
      · have e : evenCoordsNorm y = DeckPeriodicTubeSolutions.threeHalvesRadius x := h1 (by linarith)
        show (4 : ℝ) ≤ evenCoordsNorm y
        linarith
      · by_cases hs : 1 / 4 ≤ DeckPeriodicTubeSolutions.threeHalvesRadius x
        · have e : evenCoordsNorm y = DeckPeriodicTubeSolutions.threeHalvesRadius x := h1 hs
          show evenCoordsNorm y ≤ 11 / 10
          linarith
        · have e : evenCoordsNorm y < 1 / 4 := h2 (not_le.mp hs)
          show evenCoordsNorm y ≤ 11 / 10
          linarith
  · intro p hp
    rw [himg] at hp
    rw [hSτ]
    have hnC : p ∉ 𝔞.chartMap .centralRegion '' TubeModelGeometry.fillingDomain := fun h => hp (Or.inl h)
    have hnH : ∀ y ∈ TubeModelGeometry.halfPuncturedTubeDomain (E.innerRadius + 2), 𝔞.expChartPoint (E.chart y) ≠ p := fun y hy h => hp (Or.inr ⟨y, hy, h⟩)
    have hΩ : p ∈ 𝔞.complementImageClosedBall := by
      by_contra hpΩ
      obtain ⟨-, -, -, -, -, hnot, -⟩ := (Fact.out : ChartFrameSystemExists) c C₁ C₀ C R η 𝔞 hU
      rcases hnot p hpΩ with ⟨u, hu, hq⟩ | ⟨u, ⟨hT, hz⟩, hr, hq⟩
      · exact hnC ⟨u, hu, hq⟩
      · refine hnH u ⟨hz, ?_, hT.2.1⟩ ?_
        · show evenCoordsNorm u < E.innerRadius + 2
          norm_num [TubeModelGeometry.invTubeRadius] at hr
          linarith
        · rw [E.chart_eq_collarChart u hT]
          exact hq
    by_cases hτ : τ 1 p ≤ R + 1
    · rcases hcov p hτ with h | ⟨y, hy, -, rfl⟩
      · exact absurd h hnC
      · by_cases hry : evenCoordsNorm y < E.innerRadius + 2
        · exact absurd rfl (hnH y ⟨hy.1, hry, hy.2.2⟩)
        · push Not at hry
          obtain ⟨-, eτ, eζ, -⟩ := hval y hy
          obtain ⟨-, -, -, -, -, -, -, -, -, hz1⟩ := (Fact.out : TubeModelGeometry.CutoffCoordinateBounds).2.1 (TubeModelGeometry.evenCoordsToComplex y)
          rw [eτ, eζ]
          exact ⟨hTge0 _ (by linarith), hΩ, fun _ => hz1 (show (4 : ℝ) ≤ evenCoordsNorm y by linarith)⟩
    · push Not at hτ
      exact ⟨by linarith, hΩ, fun h => absurd h (not_le.mpr (by linarith))⟩

instance instFactHasThinTubeEndOfCollarEnd
    [Fact BubbleGluing.ChartFrameSystemExists] [Fact BubbleGluing.SameImageCriteria] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact FrameCarryingLaws] [Fact TubeModelGeometry.TubeAndFillingCharts]
    [Fact TubeModelGeometry.CutoffCoordinateBounds] [Fact TubeModelGeometry.AdaptedChartFrameProperties] [Fact TubeModelGeometry.ExistsTubeChartOfHalfTube] : Fact BubbleGluing.HasThinTubeEndOfCollarEnd := ⟨assemblyAtEndTime⟩

end MonopoleEquations
