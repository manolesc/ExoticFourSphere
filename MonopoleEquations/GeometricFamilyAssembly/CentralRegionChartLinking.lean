import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient

namespace CentralChartLinking
open BubbleGluing

variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ} (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η)

lemma invTubeRadius_pos : (0 : ℝ) < TubeModelGeometry.invTubeRadius := by norm_num [TubeModelGeometry.invTubeRadius]

lemma continuous_evenCoordsToComplex : Continuous TubeModelGeometry.evenCoordsToComplex := by
  have : TubeModelGeometry.evenCoordsToComplex = fun y : RealFourSpace => ((y 0 : ℝ) : ℂ) + ((y 2 : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex]
  rw [this]; fun_prop

lemma norm_fillingChartMap_snd [Fact TubeModelGeometry.TubeAndFillingCharts] (u : RealFourSpace) :
    ‖(TubeModelGeometry.fillingChartMap (-1) u).2‖ = ‖TubeModelGeometry.evenCoordsToComplex u‖ / (4 * TubeModelGeometry.invTubeRadius ^ 2) :=
  ((Fact.out : TubeModelGeometry.TubeAndFillingCharts).2.2.2.2.2 (-1) (Or.inr rfl)).2.2.2.1 u

lemma norm_fillingChartMap_snd_lt_of_mem_chartDomain [Fact TubeModelGeometry.TubeAndFillingCharts] {u : RealFourSpace} (hu : u ∈ 𝔞.chartDomain .centralRegion) : ‖(TubeModelGeometry.fillingChartMap (-1) u).2‖ < 1 / 4 := by
  have hu' : ‖TubeModelGeometry.evenCoordsToComplex u‖ < TubeModelGeometry.invTubeRadius ^ 2 := hu
  rw [norm_fillingChartMap_snd, div_lt_iff₀ (by have := invTubeRadius_pos; positivity)]
  linarith

lemma linkedWithEqualValues_centralRegion_of_chartMap_eq [Fact ChartFrameSystemExists] [Fact FrameCarryingLaws] [Fact TubeModelGeometry.TubeAndFillingCharts] (hUM : ModelFrameRegionProperties c 𝔞.gluingData) {u v : RealFourSpace}
    (hu : u ∈ 𝔞.chartDomain .centralRegion) (hv : v ∈ 𝔞.chartDomain .centralRegion) (h : 𝔞.chartMap .centralRegion u = 𝔞.chartMap .centralRegion v) : 𝔞.LinkedWithEqualValues .centralRegion u .centralRegion v := by
  have hCh := (Fact.out : TubeModelGeometry.TubeAndFillingCharts).2.2.2.2.2 (-1) (Or.inr rfl)
  have hnot : ¬ 𝔞.chartMap .centralRegion u ∈ 𝔞.complementImageClosedBall := ((Fact.out : ChartFrameSystemExists) c C₁ C₀ C R η 𝔞 hUM).2.2.2.2.1 u hu
  have hmem : ∀ {w : RealFourSpace}, w ∈ 𝔞.chartDomain .centralRegion → TubeModelGeometry.fillingChartMap (-1) w ∈ (univ ×ˢ ball (0 : ℂ) 1 : Set (CircleProdCircle × ℂ)) := by
    intro w hw
    refine ⟨trivial, ?_⟩
    rw [mem_ball_zero_iff]; linarith [norm_fillingChartMap_snd_lt_of_mem_chartDomain 𝔞 hw]
  have heq : TubeModelGeometry.fillingChartMap (-1) u = TubeModelGeometry.fillingChartMap (-1) v := 𝔞.quotientFilling.solidTorusMap_injOn (hmem hu) (hmem hv) h
  obtain ⟨a, b, rfl⟩ := (hCh.2.2.2.2.1 u v).1 heq
  refine ⟨⟨TubeModelGeometry.fillingDeckTransformation (-1) a b, rfl, ?_, ?_, fun s => ?_⟩, rfl, fun s => ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨hl, -, he, -⟩ := 𝔞.collarGeometry.parameter_bounds 0
    exact (hCh.2.2.2.2.2.1 _ _ hl he a b u).1
  · refine Filter.Eventually.of_forall fun y => ?_
    show 𝔞.quotientFilling.solidTorusMap (TubeModelGeometry.fillingChartMap (-1) (TubeModelGeometry.fillingDeckTransformation (-1) a b y)) = 𝔞.quotientFilling.solidTorusMap (TubeModelGeometry.fillingChartMap (-1) y)
    rw [(hCh.2.2.2.2.1 y _).2 ⟨a, b, rfl⟩]
  · obtain ⟨hl, -, he, -⟩ := 𝔞.collarGeometry.parameter_bounds s
    exact (Fact.out : FrameCarryingLaws).linearCondition_of_imp (hCh.2.2.2.2.2.1 _ _ hl he a b u).2 (fun hq => hnot hq)

lemma evenCoordsToComplex_ne_zero_of_chartMap_eq [Fact SameImageCriteria] [Fact TubeModelGeometry.TubeAndFillingCharts] (hUM : ModelFrameRegionProperties c 𝔞.gluingData) {j : BubbleGluing.ChartKind} {u v : RealFourSpace}
    (hj : j ≠ .centralRegion) (hv : v ∈ 𝔞.chartDomain j) (h : 𝔞.chartMap .centralRegion u = 𝔞.chartMap j v) : TubeModelGeometry.evenCoordsToComplex u ≠ 0 := by
  intro hz
  have hP := (Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hUM
  have hb : 𝔞.chartMap .centralRegion u = 𝔞.quotientFilling.solidTorusMap ((TubeModelGeometry.fillingChartMap (-1) u).1, 0) := by
    show 𝔞.quotientFilling.solidTorusMap (TubeModelGeometry.fillingChartMap (-1) u) = _
    congr 1
    refine Prod.ext rfl ?_
    simp [TubeModelGeometry.fillingChartMap, hz]
  have key : ∃ y, 𝔞.quotientModel.tubularInvolution.involution y ≠ y ∧ 𝔞.chartMap j v = 𝔞.quotientFilling.quotientMap y := by
    cases j with
    | centralPiece =>
      refine ⟨_, (hP.1 ((.middle, true), realFourSpaceToComplexPair v) hv.1 (fun _ => hv)).1, rfl⟩
    | firstSidePiece =>
      refine ⟨_, (hP.1 ((.firstEnd, true), realFourSpaceToComplexPair v) hv (fun h => by cases h)).1, rfl⟩
    | secondSidePiece =>
      refine ⟨_, (hP.1 ((.secondEnd, true), realFourSpaceToComplexPair v) hv (fun h => by cases h)).1, rfl⟩
    | expChart => exact ⟨_, (hP.2.2.1 v (Or.inl hv)).2.1, rfl⟩
    | filling => exact ⟨_, (hP.2.2.1 _ (Or.inr ⟨v, hv.1, hv.2, rfl⟩)).2.1, rfl⟩
    | centralRegion => exact absurd rfl hj
  obtain ⟨y, hy, hq⟩ := key
  exact 𝔞.quotientFilling.quotientMap_ne_solidTorusMap_zero y _ hy (by rw [← hq, ← h, hb])

lemma exists_linked_of_centralRegion_of_evenCoords_ne_zero [Fact SameImageCriteria] [Fact ChartFrameSystemExists] [Fact FrameCarryingLaws] [Fact TubeModelGeometry.TubeAndFillingCharts] [Fact TubeModelGeometry.FillingChartIsometricToAdaptedChart] [Fact TubeModelGeometry.CutoffCoordinateBounds]
    (hUM : ModelFrameRegionProperties c 𝔞.gluingData) {u : RealFourSpace} (hu : u ∈ 𝔞.chartDomain .centralRegion) (hz : TubeModelGeometry.evenCoordsToComplex u ≠ 0) :
    ∃ x ∈ 𝔞.chartDomain .filling, 𝔞.chartMap .centralRegion u = 𝔞.chartMap .filling x ∧ 𝔞.LinkedWithEqualValues .centralRegion u .filling x := by
  have hP := (Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hUM
  have hCh := (Fact.out : TubeModelGeometry.TubeAndFillingCharts).2.2.2.2.2 (-1) (Or.inr rfl)
  have hfB : simplyConnectedFillingMatrix = TubeModelGeometry.gluingMatrix (-1) := hP.2.2.2.2.2.2.2
  have h6 := hP.2.2.2.2.2.1
  have hr := invTubeRadius_pos
  have hu' : ‖TubeModelGeometry.evenCoordsToComplex u‖ < TubeModelGeometry.invTubeRadius ^ 2 := hu
  have hnot : ¬ 𝔞.chartMap .centralRegion u ∈ 𝔞.complementImageClosedBall := ((Fact.out : ChartFrameSystemExists) c C₁ C₀ C R η 𝔞 hUM).2.2.2.2.1 u hu
  obtain ⟨x, hxA, hfx, hnx⟩ := hCh.2.2.2.2.2.2 u hz
  have hxs : ‖TubeModelGeometry.evenCoordsToComplex x‖ < TubeModelGeometry.invTubeRadius / 2 := by
    by_contra hc; replace hc := not_lt.mp hc
    nlinarith [norm_nonneg (TubeModelGeometry.evenCoordsToComplex x)]
  have hx0 : |x 0| < TubeModelGeometry.invTubeRadius / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm (TubeModelGeometry.evenCoordsToComplex x)) hxs
  have hx2 : |x 2| < TubeModelGeometry.invTubeRadius / 2 := lt_of_le_of_lt (Complex.abs_im_le_norm (TubeModelGeometry.evenCoordsToComplex x)) hxs
  have hr' : TubeModelGeometry.invTubeRadius / 2 < 10 := by norm_num [TubeModelGeometry.invTubeRadius]
  have hxP : x ∈ 𝔞.chartDomain .filling :=
    ⟨⟨by linarith, by linarith [neg_abs_le (x 2)], by linarith [le_abs_self (x 2)]⟩, hxA⟩
  have h4 : ‖TubeModelGeometry.evenCoordsToComplex u‖ < 4 * TubeModelGeometry.invTubeRadius ^ 2 := by nlinarith
  refine ⟨x, hxP, (h6 u hz h4 x (hfB ▸ hfx)).1, ?_⟩
  have h16 : ‖TubeModelGeometry.evenCoordsToComplex u‖ < 1 / 16 := by
    have : TubeModelGeometry.invTubeRadius ^ 2 < 1 / 16 := by norm_num [TubeModelGeometry.invTubeRadius]
    linarith
  obtain ⟨φ, hφu, hsm, hev, hlin⟩ := (Fact.out : TubeModelGeometry.FillingChartIsometricToAdaptedChart) (-1) (Or.inr rfl) u hz h16 x hfx
  have hxs' : ‖TubeModelGeometry.evenCoordsToComplex x‖ ≤ 11 / 10 := by
    have : TubeModelGeometry.invTubeRadius / 2 < 11 / 10 := by norm_num [TubeModelGeometry.invTubeRadius]
    linarith
  have hxs'' : ‖TubeModelGeometry.evenCoordsToComplex x‖ ≤ 16 / 5 := by linarith
  have hcut := (Fact.out : TubeModelGeometry.CutoffCoordinateBounds).2.1 (TubeModelGeometry.evenCoordsToComplex x)
  refine ⟨⟨φ, hφu, hsm, ?_, fun s => ?_⟩, ?_, fun s => ⟨rfl, rfl, ?_⟩⟩
  · have hopen : ∀ᶠ y in 𝓝 u, TubeModelGeometry.evenCoordsToComplex y ≠ 0 ∧ ‖TubeModelGeometry.evenCoordsToComplex y‖ < 4 * TubeModelGeometry.invTubeRadius ^ 2 := by
      have hcont := continuous_evenCoordsToComplex.continuousAt (x := u)
      exact (hcont.eventually (isOpen_ne.mem_nhds hz)).and
        (((continuous_norm.comp continuous_evenCoordsToComplex).continuousAt (x := u)).eventually (isOpen_Iio.mem_nhds h4))
    filter_upwards [hopen, hev] with y hy hy'
    exact (h6 y hy.1 hy.2 (φ y) (hfB ▸ hy')).1.symm
  · obtain ⟨hl, -, he, -⟩ := 𝔞.collarGeometry.parameter_bounds s
    exact (Fact.out : FrameCarryingLaws).linearCondition_of_imp (hlin _ _ hl he).self_of_nhds (fun hq => hnot hq)
  · show (0 : ℝ) = TubeModelGeometry.innerCutoff (TubeModelGeometry.evenCoordsToComplex x)
    exact (hcut.2.2.2.2.2.2.1 hxs').symm
  · show (0 : ℝ) = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex x)
    exact (hcut.2.2.2.2.2.2.2.2.1 hxs'').symm

end CentralChartLinking

open BubbleGluing in
theorem centralRegionChartLinked [Fact SameImageCriteria] [Fact ChartFrameSystemExists] [Fact LinkedWithEqualValuesIsEquivalence] [Fact FillingChartLinked] [Fact FrameCarryingLaws] [Fact TubeModelGeometry.TubeAndFillingCharts]
    [Fact TubeModelGeometry.FillingChartIsometricToAdaptedChart] [Fact TubeModelGeometry.CutoffCoordinateBounds] : CentralRegionChartLinked := by
  intro c C₁ C₀ C R η 𝔞 hUM j u hu v hv h
  by_cases hj : j = .centralRegion
  · subst hj; exact CentralChartLinking.linkedWithEqualValues_centralRegion_of_chartMap_eq 𝔞 hUM hu hv h
  obtain ⟨x, hx, hCP, hL⟩ := CentralChartLinking.exists_linked_of_centralRegion_of_evenCoords_ne_zero 𝔞 hUM hu (CentralChartLinking.evenCoordsToComplex_ne_zero_of_chartMap_eq 𝔞 hUM hj hv h)
  have hPj : 𝔞.LinkedWithEqualValues .filling x j v := by
    have hP := (Fact.out : FillingChartLinked) c C₁ C₀ C R η 𝔞 hUM
    have e : 𝔞.chartMap .filling x = 𝔞.chartMap j v := hCP ▸ h
    cases j with
    | centralPiece => exact hP.2.2.1 x hx v hv e
    | firstSidePiece => exact hP.2.2.2.1 x hx v hv e
    | secondSidePiece => exact hP.2.2.2.2 x hx v hv e
    | expChart => exact hP.2.1 x hx v hv e
    | filling => exact hP.1 x hx v hv e
    | centralRegion => exact absurd rfl hj
  exact (((Fact.out : LinkedWithEqualValuesIsEquivalence) c C₁ C₀ C R η 𝔞 hUM .centralRegion u hu).2 .filling x hx hL).2 j v hv hPj

end MonopoleEquations
