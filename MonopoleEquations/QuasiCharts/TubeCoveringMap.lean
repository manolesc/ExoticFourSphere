import MonopoleEquations.QuasiCharts.CoverToFillingChartInjective
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace TubeCoveringMap
open TubeModelGeometry

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {ι : Type} {F : LocalFrameSystem X ι} {Ω : Set X}
  {s : ℝ} {k : ℤ} {l ε Rm : ℝ} {πA πC : RealFourSpace → X}

theorem tubeCoveringMap_of_mem_fillingDomain (x : RealFourSpace) (hx : x ∈ fillingDomain) : tubeCoveringMap k l ε πA πC x = πC (coverToFillingChart l ε x) := by
  simp [tubeCoveringMap, hx]

theorem tubeCoveringMap_of_not_mem_fillingDomain (x : RealFourSpace) (hx : x ∉ fillingDomain) : tubeCoveringMap k l ε πA πC x = πA (adaptedChartLift k l ε 0 x) := by
  simp [tubeCoveringMap, hx]

theorem tubeCoveringMap_eq_adaptedChartLift (hZ : IsRadialChange) (hM : BranchedCoverMetricProperties) (hB : ModelDataCompatibility) (hL : SectorLiftProperties)
    (hk : k = 1 ∨ k = -1) (hl : 0 < l) (hε : 0 < ε) (hR : 1 ≤ Rm)
    (hT : AdaptedTubeCharts F Ω s k l ε Rm πA πC) (β : ℝ) (y : RealFourSpace) (hy : DeckPeriodicTubeSolutions.threeHalvesRadius y < Rm) (hy0 : evenCoordsToComplex y ≠ 0) :
    tubeCoveringMap k l ε πA πC y = πA (adaptedChartLift k l ε β y) := by
  obtain ⟨-, h2, -, -, h5, -, -⟩ := hL k l ε hk hl hε
  have hR4 : (1 : ℝ) / 4 ≤ Rm := by linarith
  have hdβ := adaptedChartLift_mem_puncturedTubeDomain hZ hM hB k l ε β Rm y hy0 hy hR4
  have hd0 := adaptedChartLift_mem_puncturedTubeDomain hZ hM hB k l ε 0 Rm y hy0 hy hR4
  have hpr : branchedCoverMap (adaptedChartLift k l ε 0 y) = branchedCoverMap (adaptedChartLift k l ε β y) := (h2 y hy0).2 0 β
  by_cases hU : y ∈ fillingDomain
  · rw [tubeCoveringMap_of_mem_fillingDomain y hU]
    refine (hT.filling_eq_adapted_iff _ ((coverToFillingChart_mem_fillingDomain_iff l ε y).mpr hU) _ hdβ).mpr ⟨?_, ?_⟩
    · rw [evenCoordsToComplex_coverToFillingChart]; exact hy0
    · rw [h5 y hy0 (norm_evenCoordsToComplex_lt_of_mem_fillingDomain y hU), hpr]
  · rw [tubeCoveringMap_of_not_mem_fillingDomain y hU]
    exact (hT.adapted_eq_iff _ hd0 _ hdβ).mpr hpr

theorem evenCoordsToComplex_ne_zero_of_mem_slitSector (β : ℝ) (x : RealFourSpace) (hx : x ∈ slitSector β) : evenCoordsToComplex x ≠ 0 := by
  intro h
  have : evenCoordsToComplex x * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane := hx
  rw [h, zero_mul] at this
  exact Complex.slitPlane_ne_zero this rfl

theorem tubeCoveringMap_eq_iff_exists_deckTransform (hZ : IsRadialChange) (hM : BranchedCoverMetricProperties) (hB : ModelDataCompatibility) (hL : SectorLiftProperties) (hCh : TubeAndFillingCharts)
    (hk : k = 1 ∨ k = -1) (hl : 0 < l) (hε : 0 < ε) (hR : 1 ≤ Rm) {L : DeckPeriodicTubeSolutions.DeckLattice} (hLat : IsDeckLattice k l ε L)
    (hT : AdaptedTubeCharts F Ω s k l ε Rm πA πC) (x : RealFourSpace) (hx : x ∈ DeckPeriodicTubeSolutions.tube Rm) (y : RealFourSpace) (hy : y ∈ DeckPeriodicTubeSolutions.tube Rm) :
    tubeCoveringMap k l ε πA πC x = tubeCoveringMap k l ε πA πC y ↔ ∃ a b : ℤ, y = L.deckTransform a b x := by
  obtain ⟨-, -, h3, -, -, -, h7⟩ := hL k l ε hk hl hε
  have d5 := (hCh.2.2.2.2.2 k hk).2.2.2.2.1
  have hR4 : (1 : ℝ) / 4 ≤ Rm := by linarith
  have hω : PlanarFieldEquations.cubeRootOfUnity ≠ 0 := by rw [← hB.2.1]; exact Complex.exp_ne_zero _
  by_cases hx0 : evenCoordsToComplex x = 0 <;> by_cases hy0 : evenCoordsToComplex y = 0
  · rw [tubeCoveringMap_of_mem_fillingDomain x (mem_fillingDomain_of_evenCoordsToComplex_eq_zero x hx0), tubeCoveringMap_of_mem_fillingDomain y (mem_fillingDomain_of_evenCoordsToComplex_eq_zero y hy0),
      hT.filling_eq_iff _ ((coverToFillingChart_mem_fillingDomain_iff l ε x).mpr (mem_fillingDomain_of_evenCoordsToComplex_eq_zero x hx0)) _ ((coverToFillingChart_mem_fillingDomain_iff l ε y).mpr (mem_fillingDomain_of_evenCoordsToComplex_eq_zero y hy0)), d5]
    constructor
    · rintro ⟨a, b, h⟩
      exact ⟨a, b, coverToFillingChart_injective hl hε (h.trans (h7 L hLat a b x).symm)⟩
    · rintro ⟨a, b, h⟩
      exact ⟨a, b, by rw [h, h7 L hLat a b x]⟩
  · rw [tubeCoveringMap_of_mem_fillingDomain x (mem_fillingDomain_of_evenCoordsToComplex_eq_zero x hx0), tubeCoveringMap_eq_adaptedChartLift hZ hM hB hL hk hl hε hR hT 0 y hy hy0]
    constructor
    · intro h
      exfalso
      have := (hT.filling_eq_adapted_iff _ ((coverToFillingChart_mem_fillingDomain_iff l ε x).mpr (mem_fillingDomain_of_evenCoordsToComplex_eq_zero x hx0)) _
        (adaptedChartLift_mem_puncturedTubeDomain hZ hM hB k l ε 0 Rm y hy0 hy hR4)).mp h
      exact this.1 (by rw [evenCoordsToComplex_coverToFillingChart]; exact hx0)
    · rintro ⟨a, b, h⟩
      exfalso; apply hy0; rw [h, evenCoordsToComplex_deckTransform, hx0, mul_zero]
  · rw [tubeCoveringMap_eq_adaptedChartLift hZ hM hB hL hk hl hε hR hT 0 x hx hx0, tubeCoveringMap_of_mem_fillingDomain y (mem_fillingDomain_of_evenCoordsToComplex_eq_zero y hy0)]
    constructor
    · intro h
      exfalso
      have := (hT.filling_eq_adapted_iff _ ((coverToFillingChart_mem_fillingDomain_iff l ε y).mpr (mem_fillingDomain_of_evenCoordsToComplex_eq_zero y hy0)) _
        (adaptedChartLift_mem_puncturedTubeDomain hZ hM hB k l ε 0 Rm x hx0 hx hR4)).mp h.symm
      exact this.1 (by rw [evenCoordsToComplex_coverToFillingChart]; exact hy0)
    · rintro ⟨a, b, h⟩
      exfalso
      have : evenCoordsToComplex y = PlanarFieldEquations.cubeRootOfUnity ^ a * evenCoordsToComplex x := by rw [h, evenCoordsToComplex_deckTransform]
      rw [hy0] at this
      exact mul_ne_zero (zpow_ne_zero a hω) hx0 this.symm
  · rw [tubeCoveringMap_eq_adaptedChartLift hZ hM hB hL hk hl hε hR hT 0 x hx hx0, tubeCoveringMap_eq_adaptedChartLift hZ hM hB hL hk hl hε hR hT 0 y hy hy0,
      hT.adapted_eq_iff _ (adaptedChartLift_mem_puncturedTubeDomain hZ hM hB k l ε 0 Rm x hx0 hx hR4) _ (adaptedChartLift_mem_puncturedTubeDomain hZ hM hB k l ε 0 Rm y hy0 hy hR4)]
    exact h3 L hLat x y hx0 hy0

theorem tubeCoveringMap_eventuallyEq_comp_adaptedChartLift (hZ : IsRadialChange) (hM : BranchedCoverMetricProperties) (hB : ModelDataCompatibility) (hL : SectorLiftProperties) (hC : CoverCoordinateDeckProperties)
    (hk : k = 1 ∨ k = -1) (hl : 0 < l) (hε : 0 < ε) (hR : 1 ≤ Rm)
    (hT : AdaptedTubeCharts F Ω s k l ε Rm πA πC) (β : ℝ) (x : RealFourSpace) (hx : x ∈ DeckPeriodicTubeSolutions.tube Rm ∩ slitSector β) :
    adaptedChartLift k l ε β x ∈ puncturedTubeDomain Rm ∧ tubeCoveringMap k l ε πA πC =ᶠ[𝓝 x] πA ∘ adaptedChartLift k l ε β ∧
    (1 / 4 ≤ DeckPeriodicTubeSolutions.threeHalvesRadius x → ‖evenCoordsToComplex (adaptedChartLift k l ε β x)‖ = DeckPeriodicTubeSolutions.threeHalvesRadius x) ∧
    (DeckPeriodicTubeSolutions.threeHalvesRadius x < 1 / 4 → ‖evenCoordsToComplex (adaptedChartLift k l ε β x)‖ < 1 / 4) := by
  obtain ⟨h1, -⟩ := hL k l ε hk hl hε
  have hR4 : (1 : ℝ) / 4 ≤ Rm := by linarith
  have hx0 := evenCoordsToComplex_ne_zero_of_mem_slitSector β x hx.2
  obtain ⟨hz, hz0⟩ := norm_modelCoordinate_adaptedChartLift hM hB k l ε β x hx0
  have hTo : IsOpen (DeckPeriodicTubeSolutions.tube Rm) := (hC.2.2.2.2.2.2.2.2.2.2.1 Rm).1
  refine ⟨adaptedChartLift_mem_puncturedTubeDomain hZ hM hB k l ε β Rm x hx0 hx.1 hR4, ?_, ?_, ?_⟩
  · filter_upwards [(hTo.inter (h1 β).1).mem_nhds hx] with y hy
    exact tubeCoveringMap_eq_adaptedChartLift hZ hM hB hL hk hl hε hR hT β y hy.1 (evenCoordsToComplex_ne_zero_of_mem_slitSector β y hy.2)
  · intro h
    rw [norm_eq_norm_modelCoordinate_of_quarter_le hZ _ hz0 (by rw [hz]; exact h), hz]
  · intro h
    exact (norm_modelCoordinate_lt_iff hZ _ (1 / 4) hz0 le_rfl).mp (by rw [hz]; exact h)

theorem image_tubeCoveringMap_tube (hZ : IsRadialChange) (hM : BranchedCoverMetricProperties) (hB : ModelDataCompatibility) (hL : SectorLiftProperties)
    (hk : k = 1 ∨ k = -1) (hl : 0 < l) (hε : 0 < ε) (hR : 1 ≤ Rm)
    (hT : AdaptedTubeCharts F Ω s k l ε Rm πA πC) (ρ : ℝ) (hρ : 1 / 4 ≤ ρ) (hρR : ρ ≤ Rm) :
    tubeCoveringMap k l ε πA πC '' DeckPeriodicTubeSolutions.tube ρ = πC '' fillingDomain ∪ πA '' puncturedTubeDomain ρ := by
  obtain ⟨-, -, -, h4, -, -, -⟩ := hL k l ε hk hl hε
  have hR4 : (1 : ℝ) / 4 ≤ Rm := by linarith
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hU : x ∈ fillingDomain
    · exact Or.inl ⟨coverToFillingChart l ε x, (coverToFillingChart_mem_fillingDomain_iff l ε x).mpr hU, (tubeCoveringMap_of_mem_fillingDomain x hU).symm⟩
    · have hx0 : evenCoordsToComplex x ≠ 0 := fun h => hU (mem_fillingDomain_of_evenCoordsToComplex_eq_zero x h)
      exact Or.inr ⟨adaptedChartLift k l ε 0 x, adaptedChartLift_mem_puncturedTubeDomain hZ hM hB k l ε 0 ρ x hx0 hx hρ, (tubeCoveringMap_of_not_mem_fillingDomain x hU).symm⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨w, hw, rfl⟩)
    · have hs := coverToFillingChart_scaled_eq hl hε y
      have hxU : (WithLp.toLp 2 ![y 0, l * y 1, y 2, ε * y 3] : RealFourSpace) ∈ fillingDomain :=
        (coverToFillingChart_mem_fillingDomain_iff l ε _).mp (by rw [hs]; exact hy)
      refine ⟨_, lt_of_lt_of_le (threeHalvesRadius_lt_of_mem_fillingDomain hM _ hxU) hρ, ?_⟩
      rw [tubeCoveringMap_of_mem_fillingDomain _ hxU, hs]
    · obtain ⟨x, hx0, hpr, hsx⟩ := h4 w hw.1
      have hxρ : DeckPeriodicTubeSolutions.threeHalvesRadius x < ρ := by rw [hsx]; exact (norm_modelCoordinate_lt_iff hZ (evenCoordsToComplex w) ρ hw.1 hρ).mpr hw.2
      refine ⟨x, hxρ, ?_⟩
      rw [tubeCoveringMap_eq_adaptedChartLift hZ hM hB hL hk hl hε hR hT 0 x (lt_of_lt_of_le hxρ hρR) hx0]
      exact (hT.adapted_eq_iff _ (adaptedChartLift_mem_puncturedTubeDomain hZ hM hB k l ε 0 Rm x hx0 (lt_of_lt_of_le hxρ hρR) hR4) _
        ⟨hw.1, lt_of_lt_of_le hw.2 hρR⟩).mpr hpr

theorem tubeCoveringMap_mem_image_fillingDomain_of_eq_zero (x : RealFourSpace) (hx : evenCoordsToComplex x = 0) : tubeCoveringMap k l ε πA πC x ∈ πC '' fillingDomain :=
  ⟨coverToFillingChart l ε x, (coverToFillingChart_mem_fillingDomain_iff l ε x).mpr (mem_fillingDomain_of_evenCoordsToComplex_eq_zero x hx), (tubeCoveringMap_of_mem_fillingDomain x (mem_fillingDomain_of_evenCoordsToComplex_eq_zero x hx)).symm⟩

theorem isOpen_fillingDomain (hB : ModelDataCompatibility) (hC : CoverCoordinateDeckProperties) : IsOpen fillingDomain := by
  have hc : Continuous evenCoordsToComplex := by rw [hB.1]; exact hC.2.2.2.2.2.2.2.2.1.continuous
  exact isOpen_lt (continuous_norm.comp hc) continuous_const

theorem isAdaptedLocalIsometry_tubeCoveringMap [IsManifold (𝓡 4) ∞ X] (hZ : IsRadialChange) (hM : BranchedCoverMetricProperties) (hB : ModelDataCompatibility) (hL : SectorLiftProperties)
    (hC : CoverCoordinateDeckProperties) (hLk : LinkEquivalenceAdaptedLocalIsometryProperties)
    (hk : k = 1 ∨ k = -1) (hl : 0 < l) (hε : 0 < ε) (hR : 1 ≤ Rm)
    (hT : AdaptedTubeCharts F Ω s k l ε Rm πA πC) :
    F.IsAdaptedLocalIsometry ∅ s (DeckPeriodicTubeSolutions.tube Rm) (tubeCoveringMap k l ε πA πC) PlanarFieldEquations.branchedCoverMetric.orthonormalFrame := by
  obtain ⟨h1, h2, -, -, -, h6, -⟩ := hL k l ε hk hl hε
  obtain ⟨-, -, -, -, -, -, -, -, -, hloc, -⟩ := hLk F ∅
  have hTo : IsOpen (DeckPeriodicTubeSolutions.tube Rm) := (hC.2.2.2.2.2.2.2.2.2.2.1 Rm).1
  apply hloc s (DeckPeriodicTubeSolutions.tube Rm) _ PlanarFieldEquations.branchedCoverMetric.orthonormalFrame ⟨hTo, hC.1.contDiffOn.mono (subset_univ _), fun x _ => hC.1.isInvertible x trivial⟩
  intro u hu
  by_cases hu0 : evenCoordsToComplex u = 0
  · have huC := mem_fillingDomain_of_evenCoordsToComplex_eq_zero u hu0
    refine ⟨fillingDomain, πC, fillingFrame l ε, coverToFillingChart l ε u, isAdaptedLocalIsometry_empty _ _ _ _ _ _ hT.filling_isAdaptedLocalIsometry, (coverToFillingChart_mem_fillingDomain_iff l ε u).mpr huC,
      coverToFillingChart l ε, rfl, (h6 u).1, ?_, fun _ => ?_⟩
    · filter_upwards [(isOpen_fillingDomain hB hC).mem_nhds huC] with y hy
      exact (tubeCoveringMap_of_mem_fillingDomain y hy).symm
    · show IsOrientedOrthogonalNormalizingIf (frameChange PlanarFieldEquations.branchedCoverMetric.orthonormalFrame (fillingFrame l ε) (coverToFillingChart l ε) u) _
      rw [(h6 u).2 (norm_evenCoordsToComplex_lt_of_mem_fillingDomain u huC)]
      refine ⟨fun v => rfl, ?_, fun h => absurd h (Set.notMem_empty _)⟩
      show 0 < LinearMap.det (LinearMap.id : RealFourSpace →ₗ[ℝ] RealFourSpace)
      rw [LinearMap.det_id]; exact one_pos
  · have hsec := (h2 u hu0).1
    have hS := tubeCoveringMap_eventuallyEq_comp_adaptedChartLift hZ hM hB hL hC hk hl hε hR hT (Complex.arg (evenCoordsToComplex u)) u ⟨hu, hsec⟩
    refine ⟨puncturedTubeDomain Rm, πA, adaptedFrame k l ε, adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex u)) u, isAdaptedLocalIsometry_empty _ _ _ _ _ _ hT.adapted_isAdaptedLocalIsometry, hS.1,
      adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex u)), rfl, ((h1 _).2 u hsec).1, hS.2.1.symm, fun _ => ?_⟩
    show IsOrientedOrthogonalNormalizingIf (frameChange PlanarFieldEquations.branchedCoverMetric.orthonormalFrame (adaptedFrame k l ε) (adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex u))) u) _
    rw [((h1 _).2 u hsec).2.2.2.1]
    obtain ⟨h, -⟩ := hB.2.2.2.2.2.2.2.2 (argBranch (Complex.arg (evenCoordsToComplex u)) u / 2)
    exact ⟨h.1, h.2.1, fun h' => absurd h' (Set.notMem_empty _)⟩

end
end TubeCoveringMap

namespace TubeModelGeometry
open TubeCoveringMap in
theorem tubeCoveringProperties_holds [Fact IsRadialChange] [Fact BranchedCoverMetricProperties] [Fact ModelDataCompatibility] [Fact SectorLiftProperties] [Fact TubeAndFillingCharts] [Fact CoverCoordinateDeckProperties]
    [Fact LinkEquivalenceAdaptedLocalIsometryProperties] : TubeCoveringProperties := by
  intro X _ _ _ ι F Ω s k l ε Rm πA πC L hk hl hε hR hLat hT
  have hZ : IsRadialChange := @Fact.out IsRadialChange _
  have hM : BranchedCoverMetricProperties := @Fact.out BranchedCoverMetricProperties _
  have hB : ModelDataCompatibility := @Fact.out ModelDataCompatibility _
  have hL : SectorLiftProperties := @Fact.out SectorLiftProperties _
  have hCh : TubeAndFillingCharts := @Fact.out TubeAndFillingCharts _
  have hC : CoverCoordinateDeckProperties := @Fact.out CoverCoordinateDeckProperties _
  have hLk : LinkEquivalenceAdaptedLocalIsometryProperties := @Fact.out LinkEquivalenceAdaptedLocalIsometryProperties _
  exact ⟨isAdaptedLocalIsometry_tubeCoveringMap hZ hM hB hL hC hLk hk hl hε hR hT,
    fun x hx y hy => tubeCoveringMap_eq_iff_exists_deckTransform hZ hM hB hL hCh hk hl hε hR hLat hT x hx y hy,
    fun β x hx => tubeCoveringMap_eventuallyEq_comp_adaptedChartLift hZ hM hB hL hC hk hl hε hR hT β x hx,
    fun x hx => tubeCoveringMap_mem_image_fillingDomain_of_eq_zero x hx,
    fun ρ hρ hρR => image_tubeCoveringMap_tube hZ hM hB hL hk hl hε hR hT ρ hρ hρR⟩

instance instFactAdaptedCover
    [Fact IsRadialChange] [Fact BranchedCoverMetricProperties] [Fact ModelDataCompatibility] [Fact SectorLiftProperties] [Fact TubeAndFillingCharts] [Fact CoverCoordinateDeckProperties]
    [Fact LinkEquivalenceAdaptedLocalIsometryProperties] : Fact TubeCoveringProperties := ⟨tubeCoveringProperties_holds⟩
end TubeModelGeometry
end MonopoleEquations
