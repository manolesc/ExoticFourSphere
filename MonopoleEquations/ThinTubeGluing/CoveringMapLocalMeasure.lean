import MonopoleEquations.ThinTubeGluing.CoveringChartChangeOfVariables
open scoped ContDiff Manifold Topology ENNReal NNReal
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace CoveringChangeOfVariables

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B}
  {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem exists_pairwise_disjoint_cover_injOn_chart [Fact LocalIsometryNaturality] (hC : CoverCoordinateDeckProperties) {D : Set RealFourSpace} (hD : MeasurableSet D) (hDW : D ⊆ tube ρ) :
    ∃ P : Fin 𝒜.numCharts × ℕ → Set RealFourSpace, Pairwise (Function.onFun Disjoint P) ∧ (∀ i, MeasurableSet (P i)) ∧
      D = ⋃ i, P i ∧ (∀ i, P i ⊆ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart i.1).source) ∧
      ∀ i, InjOn (𝒜.chart i.1 ∘ T.coveringMap) (P i) := by
  set Db : Fin 𝒜.numCharts → Set RealFourSpace := fun b => D ∩ (tube ρ ∩ T.coveringMap ⁻¹' 𝒜.disjointPiece b) with hDbdef
  have hDb : ∀ b, MeasurableSet (Db b) := fun b =>
    hD.inter (measurableSet_tube_inter_preimage T hC (DisjointPieceVolume.measurableSet_disjointPiece 𝒜 b))
  have hDbs : ∀ b, Db b ⊆ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source := fun b x hx =>
    ⟨hx.2.1, DisjointPieceVolume.disjointPiece_subset_source 𝒜 b hx.2.2⟩
  have hder : ∀ b, ∀ x ∈ Db b,
      HasFDerivWithinAt (𝒜.chart b ∘ T.coveringMap) (fderiv ℝ (𝒜.chart b ∘ T.coveringMap) x) (Db b) x := fun b x hx =>
    (hasFDerivAt_chart_comp_coveringMap T hC b (hDbs b hx)).hasFDerivWithinAt
  choose t A ht using fun b => exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
    (𝒜.chart b ∘ T.coveringMap) (Db b) (fun x => fderiv ℝ (𝒜.chart b ∘ T.coveringMap) x) (hder b) perturbationRadius perturbationRadius_ne_zero
  refine ⟨fun i => Db i.1 ∩ t i.1 i.2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, k⟩ ⟨c, l⟩ hne
    by_cases hbc : b = c
    · subst hbc
      have hkl : k ≠ l := fun h => hne (by rw [h])
      exact ((ht b).1 hkl).mono inter_subset_right inter_subset_right
    · rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      exact Set.disjoint_left.1 (DisjointPieceVolume.pairwise_disjoint_disjointPiece 𝒜 hbc) hx.1.2.2 hx'.1.2.2
  · exact fun i => (hDb _).inter ((ht _).2.1 _)
  · ext x
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := DisjointPieceVolume.exists_mem_disjointPiece 𝒜 (T.coveringMap x)
      have hxD : x ∈ Db b := ⟨hx, hDW hx, hb⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((ht b).2.2.1 hxD)
      exact mem_iUnion.2 ⟨(b, k), hxD, hk⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hi.1.1
  · exact fun i x hx => hDbs i.1 hx.1
  · rintro ⟨b, k⟩
    rcases (Db b).eq_empty_or_nonempty with h | h
    · intro x hx; simp only [h, empty_inter] at hx; exact hx.elim
    · obtain ⟨y, hy, hyA⟩ := (ht b).2.2.2.2 h k
      apply injOn_of_approximatesLinearOn (A := A b k)
      · rw [hyA]; exact isInvertible_fderiv_chart_comp_coveringMap T hC b (hDbs b hy)
      · exact (ht b).2.2.2.1 k

theorem lintegral_image_chart_piece_eq [Fact LocalIsometryNaturality] (hC : CoverCoordinateDeckProperties) (b : Fin 𝒜.numCharts) {P : Set RealFourSpace} (hP : MeasurableSet P)
    (hPs : P ⊆ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) (hinj : InjOn (𝒜.chart b ∘ T.coveringMap) P) {u : X → ℝ≥0∞}
    (hu : Measurable u) :
    MeasurableSet (T.coveringMap '' P) ∧
      ∫⁻ p in T.coveringMap '' P, u p ∂M.frameGeometry.frameVolumeMeasure = ∫⁻ x in P, u (T.coveringMap x) * ENNReal.ofReal (branchedCoverMetric.volumeDensity (planeComplexCoord x)) := by
  have hψinj : InjOn T.coveringMap P := fun x hx y hy h => hinj hx hy (by simp only [Function.comp, h])
  have hS : MeasurableSet (T.coveringMap '' P) :=
    hP.image_of_continuousOn_injOn (T.continuousOn_coveringMap.mono fun x hx => (hPs hx).1) hψinj
  have hSs : T.coveringMap '' P ⊆ (𝒜.chart b).source := by rintro _ ⟨x, hx, rfl⟩; exact (hPs hx).2
  refine ⟨hS, ?_⟩
  rw [ChartMeasureIntegration.setLIntegral_eq_lintegral_chart_image M.frameGeometry b hu hS hSs, ← image_comp,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hP
      (fun x hx => (hasFDerivAt_chart_comp_coveringMap T hC b (hPs hx)).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hP (fun x hx => ?_)
  simp only [Function.comp]
  rw [(𝒜.chart b).left_inv (hPs hx).2, volumeDensity_eq_abs_det_mul_frame_volumeDensity T hC b (hPs hx), ENNReal.ofReal_mul (abs_nonneg _)]
  simp only [Function.comp]
  change _ * (_ * ENNReal.ofReal ((M.frame b).volumeDensity _)) = _
  ring

theorem lintegral_image_coveringMap_eq [Fact LocalIsometryNaturality] (hC : CoverCoordinateDeckProperties) {D : Set RealFourSpace} (hD : MeasurableSet D) (hDtube : D ⊆ tube ρ)
    (hinj : InjOn T.coveringMap D) {f : X → ℝ≥0∞} (hf : Measurable f) :
    MeasurableSet (T.coveringMap '' D) ∧
      ∫⁻ p in T.coveringMap '' D, f p ∂M.frameGeometry.frameVolumeMeasure = ∫⁻ x in D, f (T.coveringMap x) * ENNReal.ofReal (branchedCoverMetric.volumeDensity (planeComplexCoord x)) := by
  obtain ⟨P, hdisj, hPm, hDP, hPs, hPinj⟩ := exists_pairwise_disjoint_cover_injOn_chart T hC hD hDtube
  have key := fun i : Fin 𝒜.numCharts × ℕ => lintegral_image_chart_piece_eq T hC i.1 (hPm i) (hPs i) (hPinj i) hf
  have hPD : ∀ i, P i ⊆ D := fun i => hDP ▸ subset_iUnion P i
  have himg : T.coveringMap '' D = ⋃ i, T.coveringMap '' P i := by rw [← image_iUnion, ← hDP]
  have hdisj' : Pairwise (Function.onFun Disjoint fun i => T.coveringMap '' P i) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have := hinj (hPD j hy) (hPD i hx) hxy
    subst this
    exact Set.disjoint_left.1 (hdisj hij) hx hy
  have hm : ∀ i, MeasurableSet (T.coveringMap '' P i) := fun i => (key i).1
  refine ⟨himg ▸ MeasurableSet.iUnion hm, ?_⟩
  rw [himg, lintegral_iUnion hm hdisj']
  have hR : ∫⁻ x in D, f (T.coveringMap x) * ENNReal.ofReal (branchedCoverMetric.volumeDensity (planeComplexCoord x)) =
      ∫⁻ x in ⋃ i, P i, f (T.coveringMap x) * ENNReal.ofReal (branchedCoverMetric.volumeDensity (planeComplexCoord x)) := by rw [← hDP]
  rw [hR, lintegral_iUnion hPm hdisj]
  congr 1; funext i; exact (key i).2

def localMeasure (D : Set RealFourSpace) : Measure RealFourSpace := (volume.restrict D).withDensity fun x => ENNReal.ofReal (branchedCoverMetric.volumeDensity (planeComplexCoord x))

theorem aemeasurable_coveringMap_localMeasure (hC : CoverCoordinateDeckProperties) {D : Set RealFourSpace} (hDtube : D ⊆ tube ρ) : AEMeasurable T.coveringMap (localMeasure D) :=
  ((T.continuousOn_coveringMap.aemeasurable (isOpen_tube hC ρ).measurableSet).mono_measure
    (Measure.restrict_mono hDtube le_rfl)).mono_ac (withDensity_absolutelyContinuous _ _)

theorem measurable_ofReal_volumeDensity (hC : CoverCoordinateDeckProperties) : Measurable fun x => ENNReal.ofReal (branchedCoverMetric.volumeDensity (planeComplexCoord x)) :=
  ENNReal.measurable_ofReal.comp (continuous_volumeDensity_complexCoord hC).measurable

theorem lintegral_map_coveringMap_localMeasure (hC : CoverCoordinateDeckProperties) {D : Set RealFourSpace} (hDtube : D ⊆ tube ρ) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂Measure.map T.coveringMap (localMeasure D) = ∫⁻ x in D, g (T.coveringMap x) * ENNReal.ofReal (branchedCoverMetric.volumeDensity (planeComplexCoord x)) := by
  have h2 : AEMeasurable T.coveringMap (volume.restrict D) :=
    (T.continuousOn_coveringMap.aemeasurable (isOpen_tube hC ρ).measurableSet).mono_measure (Measure.restrict_mono hDtube le_rfl)
  rw [lintegral_map' hg.aemeasurable (aemeasurable_coveringMap_localMeasure T hC hDtube), localMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_ofReal_volumeDensity hC).aemeasurable
      (g := fun x => g (T.coveringMap x)) (hg.comp_aemeasurable h2)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]; ring

theorem restrict_volume_image_eq_map_localMeasure [Fact LocalIsometryNaturality] (hC : CoverCoordinateDeckProperties) {D : Set RealFourSpace} (hD : MeasurableSet D) (hDtube : D ⊆ tube ρ)
    (hinj : InjOn T.coveringMap D) : M.frameGeometry.frameVolumeMeasure.restrict (T.coveringMap '' D) = Measure.map T.coveringMap (localMeasure D) := by
  ext S hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS,
    lintegral_map_coveringMap_localMeasure T hC hDtube (measurable_one.indicator hS),
    (lintegral_image_coveringMap_eq T hC hD hDtube hinj (measurable_one.indicator hS)).2]

end CoveringChangeOfVariables
end MonopoleEquations
