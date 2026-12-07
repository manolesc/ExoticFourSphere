import MonopoleEquations.ThinTubeGluing.TransitionPotentialDeckTransform
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B}
  {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

structure LocalInverseWithLift (b : Fin 𝒜.numCharts) (y : RealFourSpace) (V W : Set RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid 2 2) (χ : RealFourSpace → RealFourSpace) : Prop where
  isOpen : IsOpen V
  mem : y ∈ V
  contDiffOn : ContDiffOn ℝ ∞ χ V
  mapsTo : MapsTo χ V W
  liftAtPreimage : ∀ y' ∈ V, LiftAtPreimage T b y' (χ y') W k

theorem LocalInverseWithLift.of_mem {b y V W k χ} (h : LocalInverseWithLift T b y V W k χ) {y'} (hy : y' ∈ V) : LocalInverseWithLift T b y' V W k χ :=
  ⟨h.isOpen, hy, h.contDiffOn, h.mapsTo, h.liftAtPreimage⟩

theorem LocalInverseWithLift.isOpen_and_isTransition_inverse {b y V W k χ} (h : LocalInverseWithLift T b y V W k χ) :
    IsOpen (W ∩ (𝒜.chart b ∘ T.coveringMap) ⁻¹' V) ∧
    IsTransition (M.frame b) V branchedCoverMetric.orthonormalFrame (W ∩ (𝒜.chart b ∘ T.coveringMap) ⁻¹' V) χ (fun y' => star (k (χ y'))) := by
  have d := h.liftAtPreimage y h.mem
  have sub : W ⊆ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source := d.diagonalLift.subset
  have hcont : ContinuousOn (𝒜.chart b ∘ T.coveringMap) W :=
    (𝒜.chart b).continuousOn.comp (T.continuousOn_coveringMap.mono fun z hz => (sub hz).1) fun z hz => (sub hz).2
  have oU := hcont.isOpen_inter_preimage d.isOpen h.isOpen
  have T1 : IsTransition branchedCoverMetric.orthonormalFrame (W ∩ (𝒜.chart b ∘ T.coveringMap) ⁻¹' V) (M.frame b) V (𝒜.chart b ∘ T.coveringMap) k :=
    isTransition_restrict d.diagonalLift.transition oU inter_subset_left h.isOpen (fun y' hy' => (h.liftAtPreimage y' hy').mem_chartTarget) fun z hz => hz.2
  refine ⟨oU, (Fact.out : TransitionGroupoidLaws).isTransition_inv T1 h.contDiffOn (fun y' hy' => ⟨h.mapsTo hy', ?_⟩)
    fun y' hy' => (h.liftAtPreimage y' hy').chart_coveringMap_eq⟩
  show 𝒜.chart b (T.coveringMap (χ y')) ∈ V
  rw [(h.liftAtPreimage y' hy').chart_coveringMap_eq]; exact hy'

theorem exists_localInverseWithLift_of_liftAtPreimage [Fact TubeChartRadiusProperties] (hB : B.HasDiagonalTransitions) {b y x W k} (h : LiftAtPreimage T b y x W k) :
    ∃ V χ, LocalInverseWithLift T b y V W k χ ∧ χ y = x ∧ ∀ᶠ z in 𝓝 x, χ (𝒜.chart b (T.coveringMap z)) = z := by
  have ht := (Fact.out : TubeChartRadiusProperties) X 𝒜 B M Ω L ρ T hB
  obtain ⟨W₀, σ, o₀, hx₀, s₀, inj₀, hσ, sm₀⟩ := ht.2.2.2.2.2.1 x h.mem_tube
  set W' := W ∩ W₀
  have oW' : IsOpen W' := h.isOpen.inter o₀
  have sW' : W' ⊆ tube ρ := fun z hz => s₀ hz.2
  have oI : IsOpen (T.coveringMap '' W') := ht.2.2.2.2.1 W' sW' oW'
  set V := 𝒜.chartTargetOver (T.coveringMap '' W') b
  have key : ∀ y' ∈ V, σ ((𝒜.chart b).symm y') ∈ W' ∧ T.coveringMap (σ ((𝒜.chart b).symm y')) = (𝒜.chart b).symm y' := by
    intro y' hy'
    obtain ⟨z, hz, hzy⟩ := hy'.2
    rw [← hzy, hσ z hz.2]; exact ⟨hz, rfl⟩
  refine ⟨V, σ ∘ (𝒜.chart b).symm, ⟨isOpen_chartTargetOver oI b, ⟨h.mem_chartTarget, ?_⟩, ?_, fun y' hy' => (key y' hy').1.1, ?_⟩, ?_, ?_⟩
  · rw [mem_preimage, h.chart_symm_eq]; exact ⟨x, ⟨h.mem, hx₀⟩, rfl⟩
  · refine (sm₀ b).mono fun y' hy' => ⟨hy'.1, ?_⟩
    obtain ⟨z, hz, hzy⟩ := hy'.2; exact ⟨z, hz.2, hzy⟩
  · intro y' hy'
    obtain ⟨k1, k2⟩ := key y' hy'
    refine ⟨k1.1, h.isOpen, h.diagonalLift, ?_⟩
    simp only [Function.comp_apply]; rw [k2]; exact (𝒜.chart b).right_inv hy'.1
  · simp only [Function.comp_apply]; rw [h.chart_symm_eq]; exact hσ x hx₀
  · filter_upwards [h.isOpen.mem_nhds h.mem, o₀.mem_nhds hx₀] with z hz hz0
    simp only [Function.comp_apply]
    rw [(𝒜.chart b).left_inv (h.diagonalLift.subset hz).2]; exact hσ z hz0

def localInversePotential (c' : RealFourSpace → FieldSpace) (b : Fin 𝒜.numCharts) (k : RealFourSpace → SpinGaugeMonoid 2 2) (χ : RealFourSpace → RealFourSpace) : GaugePotential 2 2 :=
  transitionPotential (M.frame b) χ (fun y' => star (k (χ y'))) (potentialPart c')
end

end MonopoleEquations.CoveringPushforward
