import MonopoleEquations.ThinTubeGluing.LocalGaugeEquivalenceExistence
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RealizationUniqueness
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem transportGauge_mul {a b : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) (hb : p ∈ (𝒜.chart b).source) (G G' : GaugeAmbientAlgebra 2 2) :
    transportGauge B a b p (G * G') = transportGauge B a b p G * transportGauge B a b p G' := by
  simp only [transportGauge, mul_assoc]; rw [star_mul_mul_cancel_left_of_mem_unitary (gaugeTransition_mem_unitary ha hb)]
theorem transportGauge_star {a b : Fin 𝒜.numCharts} {p : X} (G : GaugeAmbientAlgebra 2 2) : transportGauge B a b p (star G) = star (transportGauge B a b p G) := by
  simp only [transportGauge, star_mul, star_star, mul_assoc]
theorem transportGauge_mul_gaugeTransition {a b : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) (hb : p ∈ (𝒜.chart b).source) (G : GaugeAmbientAlgebra 2 2) :
    transportGauge B a b p G * gaugeTransition B a b p = gaugeTransition B a b p * G := by
  simp only [transportGauge, mul_assoc]; rw [unitary_star_mul_self (gaugeTransition_mem_unitary ha hb), mul_one]
theorem transportGauge_eq_self_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {a b : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) (hb : p ∈ (𝒜.chart b).source)
    {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ ineffectiveKernel) : transportGauge B a b p γ = γ := by
  rw [transportGauge, ← mul_comm_of_mem_ineffectiveKernel hγ, mul_assoc, unitary_mul_star_self (gaugeTransition_mem_unitary ha hb), mul_one]

theorem continuousAt_gaugeTransition {a b : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) (hb : p ∈ (𝒜.chart b).source) :
    ContinuousAt (gaugeTransition B a b) p := by
  have hadm : 𝒜.IsAdmissible := atlasPropertiesHold_proof 𝒜
  have h1 : ContinuousAt (fun y => (B.liftedTransition a b y).2.2) (𝒜.chart a p) :=
    ((continuous_snd.comp continuous_snd).comp_continuousOn (B.contDiffOn_liftedTransition a b).continuousOn).continuousAt
      ((hadm.isOpen_overlap a b).mem_nhds (chart_mem_overlap ha hb))
  exact h1.comp ((𝒜.chart a).continuousAt ha)

theorem continuousAt_of_contDiffOn_chart {V : Set X} {a : Fin 𝒜.numCharts} {F : X → GaugeAmbientAlgebra 2 2} (hV : IsOpen V) (hsrc : V ⊆ (𝒜.chart a).source)
    (hsm : ContDiffOn ℝ ∞ (F ∘ (𝒜.chart a).symm) (𝒜.chartTargetOver V a)) {q : X} (hq : q ∈ V) : ContinuousAt F q := by
  have hadm : 𝒜.IsAdmissible := atlasPropertiesHold_proof 𝒜
  have ha := hsrc hq
  have h1 : ContinuousAt (F ∘ (𝒜.chart a).symm) (𝒜.chart a q) :=
    hsm.continuousOn.continuousAt ((hadm.isOpen_chartImage V hV a).mem_nhds (chart_mem_chartTargetOver ha hq))
  have h2 := h1.comp ((𝒜.chart a).continuousAt ha)
  refine h2.congr ?_
  filter_upwards [(𝒜.chart a).open_source.mem_nhds ha] with q' hq'
  simp [(𝒜.chart a).left_inv hq']

end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ}
  {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} {R : ℝ} {yy : Fin 4 → ℝ} {H H' : RealFourSpace → GaugeAmbientAlgebra 2 2} {c₀ c₀' : Configuration 𝒜 2 2 RepresentationSpace}

variable (B) in
def gaugeComparison (A : X → Fin 𝒜.numCharts) (F : X → X → GaugeAmbientAlgebra 2 2) (i j q : X) : GaugeAmbientAlgebra 2 2 := F i q * star (transportGauge B (A i) (A j) q (F j q))

variable (B) in
open Classical in
def kernelComparison [Fact CoverCoordinateDeckProperties] (A : X → Fin 𝒜.numCharts) (F : X → X → GaugeAmbientAlgebra 2 2) (i j q : X) : IneffectiveKernel :=
  if hh : gaugeComparison B A F i j q ∈ ineffectiveKernel then (⟨gaugeComparison B A F i j q, hh⟩ : IneffectiveKernel) else 1

theorem kernelComparison_val [Fact CoverCoordinateDeckProperties] {A : X → Fin 𝒜.numCharts} {F : X → X → GaugeAmbientAlgebra 2 2} {i j q : X} (hh : gaugeComparison B A F i j q ∈ ineffectiveKernel) :
    (kernelComparison B A F i j q).1 = gaugeComparison B A F i j q := by
  have e : kernelComparison B A F i j q = (⟨gaugeComparison B A F i j q, hh⟩ : IneffectiveKernel) := by unfold kernelComparison; exact dif_pos hh
  rw [e]

variable {V : X → Set X} {A : X → Fin 𝒜.numCharts} {F : X → X → GaugeAmbientAlgebra 2 2}

theorem gaugeComparison_mem_ineffectiveKernel [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀')
    (hG : ∀ p, LocalGaugeEquivalence T R H H' c₀ c₀' p (V p) (A p) (F p)) {i j q : X} (hi : q ∈ V i) (hj : q ∈ V j) :
    gaugeComparison B A F i j q ∈ ineffectiveKernel := mul_star_transportGauge_mem_ineffectiveKernel h (hG i) (hG j) hi hj

theorem gaugeComparison_mul_gaugeComparison [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀')
    (hG : ∀ p, LocalGaugeEquivalence T R H H' c₀ c₀' p (V p) (A p) (F p)) {i j k q : X} (hi : q ∈ V i) (hj : q ∈ V j)
    (hk : q ∈ V k) : gaugeComparison B A F i j q * gaugeComparison B A F j k q = gaugeComparison B A F i k q := by
  have ha := (hG i).subset_source hi
  have hb := (hG j).subset_source hj
  have hc := (hG k).subset_source hk
  have hγ := gaugeComparison_mem_ineffectiveKernel h hG hj hk
  have e1 : transportGauge B (A i) (A j) q (gaugeComparison B A F j k q) = gaugeComparison B A F j k q := transportGauge_eq_self_of_mem_ineffectiveKernel ha hb hγ
  rw [gaugeComparison, transportGauge_mul ha hb, transportGauge_star, transportGauge_transportGauge ha hb hc] at e1
  have hTu : transportGauge B (A i) (A j) q (F j q) ∈ unitary (GaugeAmbientAlgebra 2 2) := transportGauge_mem_unitary ha hb ((hG j).mem_unitary q hj)
  show F i q * star (transportGauge B (A i) (A j) q (F j q)) * (F j q * star (transportGauge B (A j) (A k) q (F k q))) =
    F i q * star (transportGauge B (A i) (A k) q (F k q))
  rw [← e1]
  simp only [mul_assoc]
  rw [star_mul_mul_cancel_left_of_mem_unitary hTu]

theorem continuousAt_gaugeComparison [Fact CoverCoordinateDeckProperties] (hG' : ∀ p, IsOpen (V p) ∧ V p ⊆ (𝒜.chart (A p)).source ∧
    ContDiffOn ℝ ∞ (F p ∘ (𝒜.chart (A p)).symm) (𝒜.chartTargetOver (V p) (A p))) {i j q : X} (hi : q ∈ V i) (hj : q ∈ V j) :
    ContinuousAt (gaugeComparison B A F i j) q := by
  have ha := (hG' i).2.1 hi
  have hb := (hG' j).2.1 hj
  have hFi := continuousAt_of_contDiffOn_chart (hG' i).1 (hG' i).2.1 (hG' i).2.2 hi
  have hFj := continuousAt_of_contDiffOn_chart (hG' j).1 (hG' j).2.1 (hG' j).2.2 hj
  have hK := continuousAt_gaugeTransition (B := B) ha hb
  exact hFi.mul (((hK.mul hFj).mul hK.star)).star

theorem exists_locallyConstant_coboundary_kernelComparison [Fact LocallyConstantCocycleIsCoboundary] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] [SimplyConnectedSpace X]
    (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀') (hG : ∀ p, LocalGaugeEquivalence T R H H' c₀ c₀' p (V p) (A p) (F p)) :
    ∃ η : X → X → IneffectiveKernel, (∀ i, ∀ p ∈ V i, ∀ᶠ q in 𝓝 p, η i q = η i p) ∧
      ∀ i j, ∀ p ∈ V i ∩ V j, kernelComparison B A F i j p * η j p = η i p := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace RealFourSpace X
  refine (Fact.out : LocallyConstantCocycleIsCoboundary) X IneffectiveKernel X V (kernelComparison B A F) (fun i => (hG i).isOpen) (fun p => ⟨p, (hG p).mem⟩) ?_ ?_
  · intro i j p hp
    have hc := continuousAt_gaugeComparison (B := B) (fun p => ⟨(hG p).isOpen, (hG p).subset_source, (hG p).contDiffOn (A p)⟩) hp.1 hp.2
    have hpg := gaugeComparison_mem_ineffectiveKernel h hG hp.1 hp.2
    have hop : IsOpen (V i ∩ V j) := (hG i).isOpen.inter (hG j).isOpen
    filter_upwards [hop.mem_nhds hp, hc.eventually (Metric.ball_mem_nhds _ two_pos)] with q hq hq2
    have hqg := gaugeComparison_mem_ineffectiveKernel h hG hq.1 hq.2
    have hd : ‖gaugeComparison B A F i j q - gaugeComparison B A F i j p‖ < 2 := by
      rw [← dist_eq_norm]; exact Metric.mem_ball.1 hq2
    have : gaugeComparison B A F i j q = gaugeComparison B A F i j p := eq_of_mem_ineffectiveKernel_of_norm_sub_lt_two hqg hpg hd
    apply Subtype.ext
    rw [kernelComparison_val hqg, kernelComparison_val hpg, this]
  · intro i j k p hp
    apply Subtype.ext
    rw [IneffectiveKernel.val_mul, kernelComparison_val (gaugeComparison_mem_ineffectiveKernel h hG hp.1.1 hp.1.2), kernelComparison_val (gaugeComparison_mem_ineffectiveKernel h hG hp.1.2 hp.2),
      kernelComparison_val (gaugeComparison_mem_ineffectiveKernel h hG hp.1.1 hp.2)]
    exact gaugeComparison_mul_gaugeComparison h hG hp.1.1 hp.1.2 hp.2

theorem star_coboundary_mul_transportGauge_eq [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀')
    (hG : ∀ p, LocalGaugeEquivalence T R H H' c₀ c₀' p (V p) (A p) (F p)) {η : X → X → IneffectiveKernel}
    (hη : ∀ i j, ∀ p ∈ V i ∩ V j, kernelComparison B A F i j p * η j p = η i p) {i j q : X} (hi : q ∈ V i) (hj : q ∈ V j)
    {a : Fin 𝒜.numCharts} (ha : q ∈ (𝒜.chart a).source) :
    star (η j q).1 * transportGauge B a (A j) q (F j q) = star (η i q).1 * transportGauge B a (A i) q (F i q) := by
  have hγ := gaugeComparison_mem_ineffectiveKernel h hG hi hj
  have e := congrArg Subtype.val (hη i j q ⟨hi, hj⟩)
  rw [IneffectiveKernel.val_mul, kernelComparison_val hγ] at e
  have hai := (hG i).subset_source hi
  have haj := (hG j).subset_source hj
  have hT : transportGauge B (A i) (A j) q (F j q) = star (gaugeComparison B A F i j q) * F i q := by
    rw [gaugeComparison, star_mul, star_star, mul_assoc, unitary_star_mul_self ((hG i).mem_unitary q hi), mul_one]
  rw [← transportGauge_transportGauge ha hai haj, hT, transportGauge_central_mul (mul_comm_of_mem_ineffectiveKernel (star_mem_ineffectiveKernel hγ)), ← e, star_mul, mul_assoc]

end
end RealizationUniqueness
end MonopoleEquations
