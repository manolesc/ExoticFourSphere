import MonopoleEquations.ThinTubeGluing.PiecewiseConfiguration
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B}
  {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

structure LiftAtPreimage (b : Fin 𝒜.numCharts) (y : RealFourSpace) (x : RealFourSpace) (W : Set RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid 2 2) : Prop where
  mem : x ∈ W
  isOpen : IsOpen W
  diagonalLift : T.DiagonalLift b W k
  chart_coveringMap_eq : 𝒜.chart b (T.coveringMap x) = y

theorem LiftAtPreimage.mem_tube {b y x W k} (h : LiftAtPreimage T b y x W k) : x ∈ tube ρ := (h.diagonalLift.subset h.mem).1

theorem LiftAtPreimage.mem_unitary {b y x W k} (h : LiftAtPreimage T b y x W k) : k x ∈ unitary (SpinGaugeMonoid 2 2) := h.diagonalLift.transition.mem_unitary x h.mem

theorem LiftAtPreimage.coveringMap_mem_source {b y x W k} (h : LiftAtPreimage T b y x W k) : T.coveringMap x ∈ (𝒜.chart b).source := (h.diagonalLift.subset h.mem).2

theorem LiftAtPreimage.chart_symm_eq {b y x W k} (h : LiftAtPreimage T b y x W k) : (𝒜.chart b).symm y = T.coveringMap x := by
  rw [← h.chart_coveringMap_eq]; exact (𝒜.chart b).left_inv h.coveringMap_mem_source

theorem LiftAtPreimage.mem_chartTarget {b y x W k} (h : LiftAtPreimage T b y x W k) : y ∈ 𝒜.chartTarget b := by
  rw [← h.chart_coveringMap_eq]; exact (𝒜.chart b).map_source h.coveringMap_mem_source

theorem LiftAtPreimage.mem_chartTargetOver {b y x W k} (h : LiftAtPreimage T b y x W k) : y ∈ 𝒜.chartTargetOver (T.coveringMap '' tube ρ) b :=
  ⟨h.mem_chartTarget, by rw [mem_preimage, h.chart_symm_eq]; exact ⟨x, h.mem_tube, rfl⟩⟩

theorem exists_liftAtPreimage_of_mem_chartTargetOver [Fact TubeChartPullbackViaAnyLift] (hB : B.HasDiagonalTransitions) {b : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.chartTargetOver (T.coveringMap '' tube ρ) b) :
    ∃ x W k, LiftAtPreimage T b y x W k := by
  obtain ⟨x, hx, hxy⟩ := hy.2
  have hs := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hB
  have src : T.coveringMap x ∈ (𝒜.chart b).source := by rw [hxy]; exact (𝒜.chart b).map_target hy.1
  obtain ⟨k, W, hL, hxW⟩ := hs.1 b x ⟨hx, src⟩
  exact ⟨x, W, k, hxW, (hs.2 b W k hL).1, hL, by rw [hxy]; exact (𝒜.chart b).right_inv hy.1⟩

theorem exists_deckTransform_of_liftAtPreimage [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] {b y x₁ W₁ k₁ x₂ W₂ k₂} (h₁ : LiftAtPreimage T b y x₁ W₁ k₁)
    (h₂ : LiftAtPreimage T b y x₂ W₂ k₂) : ∃ m n : ℤ, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ x₂ = L.deckTransform m n x₁ ∧
      ∀ᶠ z in 𝓝 x₁, k₁ z = diagonalGaugeElement (ε : ℍ) (ε : ℍ) * (screwMotionDiagonalLift m * k₂ (L.deckTransform m n z)) := by
  have e : T.coveringMap x₁ = T.coveringMap x₂ := by rw [← h₁.chart_symm_eq, h₂.chart_symm_eq]
  obtain ⟨m, n, hmn⟩ := (T.eq_iff_exists_deckTransform x₁ h₁.mem_tube x₂ h₂.mem_tube).1 e
  obtain ⟨ε, hε, hev⟩ := diagonalLift_eventually_eq_sign_mul_deckTransform T h₁.diagonalLift h₂.diagonalLift h₁.isOpen h₂.isOpen h₁.mem (hmn ▸ h₂.mem)
  exact ⟨m, n, ε, hε, hmn, hev⟩

open Classical in
def pushForward {β : Type} (d : β) (F : SpinGaugeMonoid 2 2 → RealFourSpace → β) (b : Fin 𝒜.numCharts) (y : RealFourSpace) : β :=
  if h : ∃ x W k, LiftAtPreimage T b y x W k then F (h.choose_spec.choose_spec.choose h.choose) h.choose else d

def IsDeckInvariant {β : Type} (F : SpinGaugeMonoid 2 2 → RealFourSpace → β) : Prop :=
  ∀ (m n : ℤ) (ε : ℝ), (ε = 1 ∨ ε = -1) → ∀ x ∈ tube ρ, ∀ k ∈ unitary (SpinGaugeMonoid 2 2),
    F (diagonalGaugeElement (ε : ℍ) (ε : ℍ) * (screwMotionDiagonalLift m * k)) x = F k (L.deckTransform m n x)

theorem pushForward_eq_of_liftAtPreimage [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] {β : Type} (d : β) {F : SpinGaugeMonoid 2 2 → RealFourSpace → β}
    (hF : IsDeckInvariant (L := L) (ρ := ρ) F) {b y x W k} (h : LiftAtPreimage T b y x W k) : pushForward T d F b y = F (k x) x := by
  have hex : ∃ x W k, LiftAtPreimage T b y x W k := ⟨x, W, k, h⟩
  simp only [pushForward, dif_pos hex]
  set x₀ := hex.choose
  set W₀ := hex.choose_spec.choose
  set k₀ := hex.choose_spec.choose_spec.choose
  have h₀ : LiftAtPreimage T b y x₀ W₀ k₀ := hex.choose_spec.choose_spec.choose_spec
  obtain ⟨m, n, ε, hε, hx, hev⟩ := exists_deckTransform_of_liftAtPreimage T h h₀
  rw [hev.self_of_nhds, ← hx, hF m n ε hε x h.mem_tube _ h₀.mem_unitary, ← hx]

theorem pushForward_eq_default_of_not_exists {β : Type} (d : β) (F : SpinGaugeMonoid 2 2 → RealFourSpace → β) {b y} (h : ¬ ∃ x W k, LiftAtPreimage T b y x W k) :
    pushForward T d F b y = d := by simp only [pushForward, dif_neg h]

theorem exists_smooth_local_liftAtPreimage [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] (hB : B.HasDiagonalTransitions) {b : Fin 𝒜.numCharts} {y : RealFourSpace}
    (hy : y ∈ 𝒜.chartTargetOver (T.coveringMap '' tube ρ) b) : ∃ (V W : Set RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid 2 2) (σ : RealFourSpace → RealFourSpace),
      IsOpen V ∧ y ∈ V ∧ V ⊆ 𝒜.chartTargetOver (T.coveringMap '' tube ρ) b ∧ ContDiffOn ℝ ∞ σ V ∧ MapsTo σ V W ∧
      ∀ y' ∈ V, LiftAtPreimage T b y' (σ y') W k := by
  obtain ⟨x, W, k, h⟩ := exists_liftAtPreimage_of_mem_chartTargetOver T hB hy
  have ht := (Fact.out : TubeChartRadiusProperties) X 𝒜 B M Ω L ρ T hB
  obtain ⟨W₀, σ, o₀, hx₀, s₀, inj₀, hσ, sm₀⟩ := ht.2.2.2.2.2.1 x h.mem_tube
  set W' := W ∩ W₀
  have oW' : IsOpen W' := h.isOpen.inter o₀
  have sW' : W' ⊆ tube ρ := fun z hz => s₀ hz.2
  have oI : IsOpen (T.coveringMap '' W') := ht.2.2.2.2.1 W' sW' oW'
  set V := 𝒜.chartTargetOver (T.coveringMap '' W') b
  have oV : IsOpen V := isOpen_chartTargetOver oI b
  have key : ∀ y' ∈ V, σ ((𝒜.chart b).symm y') ∈ W' ∧ T.coveringMap (σ ((𝒜.chart b).symm y')) = (𝒜.chart b).symm y' := by
    intro y' hy'
    obtain ⟨z, hz, hzy⟩ := hy'.2
    rw [← hzy, hσ z hz.2]; exact ⟨hz, rfl⟩
  refine ⟨V, W, k, σ ∘ (𝒜.chart b).symm, oV, ⟨h.mem_chartTarget, ?_⟩, fun y' hy' => ⟨hy'.1, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_preimage, h.chart_symm_eq]; exact ⟨x, ⟨h.mem, hx₀⟩, rfl⟩
  · obtain ⟨z, hz, hzy⟩ := hy'.2; exact ⟨z, sW' hz, hzy⟩
  · refine (sm₀ b).mono fun y' hy' => ⟨hy'.1, ?_⟩
    obtain ⟨z, hz, hzy⟩ := hy'.2; exact ⟨z, hz.2, hzy⟩
  · intro y' hy'; exact (key y' hy').1.1
  · intro y' hy'
    obtain ⟨k1, k2⟩ := key y' hy'
    refine ⟨k1.1, h.isOpen, h.diagonalLift, ?_⟩
    simp only [Function.comp_apply]; rw [k2]; exact (𝒜.chart b).right_inv hy'.1
end

end MonopoleEquations.CoveringPushforward
