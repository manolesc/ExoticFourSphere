import MonopoleEquations.ThinTubeGluing.GaugeComparisonCoboundary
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

variable (B) in
def globalGaugeTransformation [Fact CoverCoordinateDeckProperties] (A : X → Fin 𝒜.numCharts) (F : X → X → GaugeAmbientAlgebra 2 2) (η : X → X → IneffectiveKernel) : 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2) :=
  fun a y => star (η ((𝒜.chart a).symm y) ((𝒜.chart a).symm y)).1 *
    transportGauge B a (A ((𝒜.chart a).symm y)) ((𝒜.chart a).symm y) (F ((𝒜.chart a).symm y) ((𝒜.chart a).symm y))

theorem globalGaugeTransformation_chart_apply [Fact CoverCoordinateDeckProperties] (η : X → X → IneffectiveKernel) {a : Fin 𝒜.numCharts} {q : X} (ha : q ∈ (𝒜.chart a).source) :
    globalGaugeTransformation B A F η a (𝒜.chart a q) = star (η q q).1 * transportGauge B a (A q) q (F q q) := by
  simp only [globalGaugeTransformation, (𝒜.chart a).left_inv ha]

theorem globalGaugeTransformation_eventuallyEq [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀')
    (hG : ∀ p, LocalGaugeEquivalence T R H H' c₀ c₀' p (V p) (A p) (F p)) {η : X → X → IneffectiveKernel}
    (hη1 : ∀ i, ∀ p ∈ V i, ∀ᶠ q in 𝓝 p, η i q = η i p)
    (hη : ∀ i j, ∀ p ∈ V i ∩ V j, kernelComparison B A F i j p * η j p = η i p) {a : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget a) :
    globalGaugeTransformation B A F η a =ᶠ[𝓝 y] fun y' => star (η ((𝒜.chart a).symm y) ((𝒜.chart a).symm y)).1 *
      ((B.liftedTransition a (A ((𝒜.chart a).symm y)) y').2.2 * F ((𝒜.chart a).symm y) ((𝒜.chart a).symm y') *
        star (B.liftedTransition a (A ((𝒜.chart a).symm y)) y').2.2) := by
  have hadm : 𝒜.IsAdmissible := atlasPropertiesHold_proof 𝒜
  set q₀ := (𝒜.chart a).symm y
  have hq₀ : q₀ ∈ V q₀ := (hG q₀).mem
  have hUO : 𝒜.chartTargetOver (V q₀) a ∈ 𝓝 y := (hadm.isOpen_chartImage _ (hG q₀).isOpen a).mem_nhds ⟨hy, hq₀⟩
  have hev : ∀ᶠ y' in 𝓝 y, η q₀ ((𝒜.chart a).symm y') = η q₀ q₀ :=
    ((𝒜.chart a).continuousAt_symm hy).eventually (hη1 q₀ q₀ hq₀)
  filter_upwards [hUO, hev] with y' hy' he
  have hsrc : (𝒜.chart a).symm y' ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hy'.1
  show star (η ((𝒜.chart a).symm y') ((𝒜.chart a).symm y')).1 *
    transportGauge B a (A ((𝒜.chart a).symm y')) ((𝒜.chart a).symm y') (F ((𝒜.chart a).symm y') ((𝒜.chart a).symm y')) = _
  rw [star_coboundary_mul_transportGauge_eq h hG hη hy'.2 (hG _).mem hsrc, he]
  simp only [transportGauge, gaugeTransition, (𝒜.chart a).right_inv hy'.1]

theorem contDiffAt_globalGaugeTransformation [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀')
    (hG : ∀ p, LocalGaugeEquivalence T R H H' c₀ c₀' p (V p) (A p) (F p)) {η : X → X → IneffectiveKernel}
    (hη1 : ∀ i, ∀ p ∈ V i, ∀ᶠ q in 𝓝 p, η i q = η i p)
    (hη : ∀ i j, ∀ p ∈ V i ∩ V j, kernelComparison B A F i j p * η j p = η i p) {a : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget a) :
    ContDiffAt ℝ ∞ (globalGaugeTransformation B A F η a) y := by
  have hadm : 𝒜.IsAdmissible := atlasPropertiesHold_proof 𝒜
  set q₀ := (𝒜.chart a).symm y
  have hq₀ : q₀ ∈ V q₀ := (hG q₀).mem
  have hO : IsOpen (𝒜.overlap a (A q₀) ∩ 𝒜.chartTargetOver (V q₀) a) := (hadm.isOpen_overlap _ _).inter (hadm.isOpen_chartImage _ (hG q₀).isOpen a)
  have hyO : y ∈ 𝒜.overlap a (A q₀) ∩ 𝒜.chartTargetOver (V q₀) a := ⟨⟨hy, (hG q₀).subset_source hq₀⟩, ⟨hy, hq₀⟩⟩
  have hK : ContDiffOn ℝ ∞ (fun y' => (B.liftedTransition a (A q₀) y').2.2) (𝒜.overlap a (A q₀) ∩ 𝒜.chartTargetOver (V q₀) a) :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn (B.contDiffOn_liftedTransition a (A q₀))).mono inter_subset_left
  have hFs : ContDiffOn ℝ ∞ (fun y' => F q₀ ((𝒜.chart a).symm y')) (𝒜.overlap a (A q₀) ∩ 𝒜.chartTargetOver (V q₀) a) :=
    ((hG q₀).contDiffOn a).mono inter_subset_right
  have hs : ContDiffOn ℝ ∞ (fun y' => star (η q₀ q₀).1 *
      ((B.liftedTransition a (A q₀) y').2.2 * F q₀ ((𝒜.chart a).symm y') * star (B.liftedTransition a (A q₀) y').2.2))
      (𝒜.overlap a (A q₀) ∩ 𝒜.chartTargetOver (V q₀) a) :=
    contDiffOn_const.mul ((hK.mul hFs).mul (contDiffOn_star hK))
  exact (hs.contDiffAt (hO.mem_nhds hyO)).congr_of_eventuallyEq (globalGaugeTransformation_eventuallyEq h hG hη1 hη hy)

theorem globalGaugeTransformation_isGaugeTransformation [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀')
    (hG : ∀ p, LocalGaugeEquivalence T R H H' c₀ c₀' p (V p) (A p) (F p)) {η : X → X → IneffectiveKernel}
    (hη1 : ∀ i, ∀ p ∈ V i, ∀ᶠ q in 𝓝 p, η i q = η i p)
    (hη : ∀ i j, ∀ p ∈ V i ∩ V j, kernelComparison B A F i j p * η j p = η i p) : B.IsGaugeTransformation (globalGaugeTransformation B A F η) := by
  refine ⟨fun a y hy => (contDiffAt_globalGaugeTransformation h hG hη1 hη hy).contDiffWithinAt, fun a y hy => ?_, fun a b y hy => ?_⟩
  · set q := (𝒜.chart a).symm y
    have hsrc : q ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hy
    exact unitary_mul_mem (mem_unitary_of_mem_ineffectiveKernel (star_mem_ineffectiveKernel (η q q).2)) (transportGauge_mem_unitary hsrc ((hG q).subset_source (hG q).mem) ((hG q).mem_unitary q (hG q).mem))
  · set q := (𝒜.chart a).symm y
    have hsa : q ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hy.1
    have hsb : q ∈ (𝒜.chart b).source := hy.2
    have hsq : q ∈ (𝒜.chart (A q)).source := (hG q).subset_source (hG q).mem
    have hyq : y = 𝒜.chart a q := ((𝒜.chart a).right_inv hy.1).symm
    have hψ : 𝒜.transition a b y = 𝒜.chart b q := rfl
    have hKg : SpinGaugeMonoid.gaugePart (B.liftedTransition a b) y = gaugeTransition B a b q := by rw [SpinGaugeMonoid.gaugePart, gaugeTransition, ← hyq]
    rw [hψ, hKg, globalGaugeTransformation_chart_apply η hsb]
    conv_lhs => rw [hyq, globalGaugeTransformation_chart_apply η hsa]
    rw [← transportGauge_transportGauge hsa hsb hsq, mul_assoc, transportGauge_mul_gaugeTransition hsa hsb, ← mul_assoc, ← mul_assoc,
      mul_comm_of_mem_ineffectiveKernel (star_mem_ineffectiveKernel (η q q).2)]

end
end RealizationUniqueness
end MonopoleEquations
