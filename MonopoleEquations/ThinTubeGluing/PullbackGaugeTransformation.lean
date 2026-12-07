import MonopoleEquations.ThinTubeGluing.ConjugatedGaugeMap
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B}
  {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem gauge_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  Unitary.mem_iff.2 (star_gauge_mul_self_and_mul_star_of_mem_unitary hk)

theorem not_exists_liftAtPreimage_transition [Fact TubeChartPullbackViaAnyLift] (hB : B.HasDiagonalTransitions) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b)
    (h : ¬ ∃ x' W k, LiftAtPreimage T a x x' W k) : ¬ ∃ x' W k, LiftAtPreimage T b (𝒜.transition a b x) x' W k := by
  rw [exists_liftAtPreimage_iff_mem_chartTargetOver T hB] at h ⊢
  intro h'
  apply h
  refine ⟨hx.1, ?_⟩
  have := h'.2
  rw [mem_preimage, chart_symm_transition hx] at this
  exact this

theorem mem_image_tube_of_radius_lt [Fact TubeChartRadiusProperties] (hB : B.HasDiagonalTransitions) {p : X} (hp : T.radius p < ρ) : p ∈ T.coveringMap '' tube ρ := by
  have ht := (Fact.out : TubeChartRadiusProperties) X 𝒜 B M Ω L ρ T hB
  have := ht.2.2.2.1 ρ le_rfl
  rw [← this]; exact hp

theorem contDiffOn_chartTarget_of_eq_const_far [Fact TubeChartRadiusProperties] (hB : B.HasDiagonalTransitions) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : 𝒜.LocalFamily W) (c : W) (ρ' : ℝ) (hρ : ρ' < ρ) (a : Fin 𝒜.numCharts)
    (hbig : ∀ y ∈ 𝒜.chartTarget a, ρ' ≤ T.radius ((𝒜.chart a).symm y) → f a y = c)
    (hin : ∀ y ∈ 𝒜.chartTargetOver (T.coveringMap '' tube ρ) a, ∃ V, IsOpen V ∧ y ∈ V ∧ ContDiffOn ℝ ∞ (f a) V) :
    ContDiffOn ℝ ∞ (f a) (𝒜.chartTarget a) := by
  have ht := (Fact.out : TubeChartRadiusProperties) X 𝒜 B M Ω L ρ T hB
  refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
  by_cases hs : ρ' < T.radius ((𝒜.chart a).symm y)
  · refine ⟨𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' {p | ρ' < T.radius p},
      (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (𝒜.chart a).open_target
        (isOpen_lt continuous_const ht.2.2.1), ⟨hy, hs⟩, ?_⟩
    exact (contDiffOn_const (c := c)).congr fun z hz => hbig z hz.1 (le_of_lt hz.2.2)
  · obtain ⟨V, oV, hyV, hV⟩ := hin y ⟨hy, mem_image_tube_of_radius_lt T hB (lt_of_le_of_lt (not_lt.1 hs) hρ)⟩
    exact ⟨V, oV, hyV, hV.mono inter_subset_right⟩

theorem exists_isGaugeTransformation_pullbackGauge_eq [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] (hB : B.HasDiagonalTransitions)
    (g' : RealFourSpace → GaugeAmbientAlgebra 2 2) (ρ' : ℝ) (hρ : ρ' < ρ) (hg : IsEquivariantGaugeTrivialFar L ρ screwMotionLift ρ' g') :
    ∃ g, B.IsGaugeTransformation g ∧ EqOn (T.pullbackGauge g) g' (tube ρ) ∧
      ∀ a, ∀ y ∈ 𝒜.chartTarget a, ρ' ≤ T.radius ((𝒜.chart a).symm y) → g a y = 1 := by
  have ht := (Fact.out : TubeChartRadiusProperties) X 𝒜 B M Ω L ρ T hB
  have hu : screwMotionLift ∈ unitary (GaugeAmbientAlgebra 2 2) := ((Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B M Ω L ρ T hB).1
  have hF := isDeckInvariant_conjugatedGaugeMap (L := L) (ρ := ρ) hu hg
  set g : 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2) := fun a y => pushForward T 1 (conjugatedGaugeMap g') a y with hgdef
  have val : ∀ {a y x W k}, LiftAtPreimage T a y x W k → g a y = conjugatedGaugeMap g' (k x) x := fun h => pushForward_eq_of_liftAtPreimage T 1 hF h
  have none : ∀ {a y}, ¬ (∃ x W k, LiftAtPreimage T a y x W k) → g a y = 1 := fun h => pushForward_eq_default_of_not_exists T 1 _ h
  have Funit : ∀ {a y x W k}, LiftAtPreimage T a y x W k → conjugatedGaugeMap g' (k x) x ∈ unitary (GaugeAmbientAlgebra 2 2) := fun h =>
    mul_mem (mul_mem (Unitary.star_mem (gauge_mem_unitary h.mem_unitary)) (hg.isSmoothUnitaryOn.mem_unitary _ h.mem_tube)) (gauge_mem_unitary h.mem_unitary)
  have big : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ρ' ≤ T.radius ((𝒜.chart a).symm y) → g a y = 1 := by
    intro a y hy hs
    by_cases hd : ∃ x W k, LiftAtPreimage T a y x W k
    · obtain ⟨x, W, k, h⟩ := hd
      rw [val h, conjugatedGaugeMap, hg.eq_one_of_le_threeHalvesRadius x h.mem_tube (by rw [h.chart_symm_eq, ht.1 x h.mem_tube] at hs; exact hs), mul_one]
      exact (star_gauge_mul_self_and_mul_star_of_mem_unitary h.mem_unitary).1
    · exact none hd
  refine ⟨g, ⟨fun a => ?_, fun a y hy => ?_, fun a b x hx => ?_⟩, fun x hx => ?_, big⟩
  · refine contDiffOn_chartTarget_of_eq_const_far T hB g 1 ρ' hρ a (big a) fun y hy => ?_
    obtain ⟨V, W, k, σ, oV, hyV, -, hσ, hmap, hd⟩ := exists_smooth_local_liftAtPreimage T hB hy
    refine ⟨V, oV, hyV, ?_⟩
    have hk : ContDiffOn ℝ ∞ (fun z => (k (σ z)).2.2) V := by
      have hL := (hd y hyV).diagonalLift
      exact (contDiff_snd.comp contDiff_snd).comp_contDiffOn (hL.transition.contDiffOn.comp hσ hmap)
    have hgs : ContDiffOn ℝ ∞ (fun z => g' (σ z)) V := by
      have hL := (hd y hyV).diagonalLift
      exact hg.isSmoothUnitaryOn.contDiffOn.comp hσ fun z hz => (hL.subset (hmap hz)).1
    refine (((contDiff_star_gaugeAmbientAlgebra.comp_contDiffOn hk).mul hgs).mul hk).congr fun z hz => ?_
    rw [val (hd z hz)]; rfl
  · by_cases hd : ∃ x W k, LiftAtPreimage T a y x W k
    · obtain ⟨x, W, k, h⟩ := hd; rw [val h]; exact Funit h
    · rw [none hd]; exact one_mem _
  · by_cases hd : ∃ x' W k, LiftAtPreimage T a x x' W k
    · obtain ⟨x₀, W, k, h⟩ := hd
      have h' := liftAtPreimage_transition T hB h hx
      rw [val h, val h']
      have e : (𝒜.chart a ∘ T.coveringMap) x₀ = x := h.chart_coveringMap_eq
      simp only [conjugatedGaugeMap, e, Prod.snd_mul, star_mul, SpinGaugeMonoid.gaugePart]
      have hb := (star_gauge_mul_self_and_mul_star_of_mem_unitary (B.liftedTransition_mem_unitary a b x hx)).2
      simp only [mul_assoc]
      rw [← mul_assoc (B.liftedTransition a b x).2.2 (star (B.liftedTransition a b x).2.2), hb, one_mul]
    · rw [none hd, none (not_exists_liftAtPreimage_transition T hB hx hd), one_mul, mul_one]
  · obtain ⟨W, h⟩ := liftAtPreimage_chosenLift T hB hx
    simp only [TubeCoveringChart.pullbackGauge]
    rw [val h, conjugatedGaugeMap]
    have hu' := star_gauge_mul_self_and_mul_star_of_mem_unitary h.mem_unitary
    simp only [← mul_assoc]
    rw [hu'.2, one_mul, mul_assoc, hu'.2, mul_one]
end

end MonopoleEquations.CoveringPushforward
