import MonopoleEquations.BubbleTreeModels.FrameChiralOperatorDistBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.SectionCoordsDistControl
open MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem dist_le_mul_dist_components_of_prod {d N k n : ℕ} {D : Set (StandardInnerSpace d)} {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V N} {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V N}
    {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s} {Cf : ℝ≥0}
    (h : LipschitzOnWith Cf (fun x => ((z x).time, (z x).spinorParameter, (z x).curvatureParameter, fun j => (χ0 x j).2, att x,
      fun v => (vx x v).energy)) D) :
    (∀ x ∈ D, ∀ x' ∈ D, |(z x).time - (z x').time| ≤ Cf * dist x x') ∧
    LipschitzOnWith Cf (fun x => (z x).spinorParameter) D ∧ LipschitzOnWith Cf (fun x => (z x).curvatureParameter) D ∧
    ∀ j, LipschitzOnWith Cf (fun x => (χ0 x j).2.1) D ∧ LipschitzOnWith Cf (fun x => (χ0 x j).2.2) D := by
  have base := fun x (hx : x ∈ D) x' (hx' : x' ∈ D) => h.dist_le_mul x hx x' hx'
  refine ⟨fun x hx x' hx' => ?_, LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_,
    LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_, fun j => ⟨LipschitzOnWith.of_dist_le_mul
      fun x hx x' hx' => ?_, LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_⟩⟩ <;>
    refine le_trans ?_ (base x hx x' hx') <;> simp only [Prod.dist_eq]
  · rw [← Real.dist_eq]; exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · refine le_trans ?_ ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _))
    exact (le_max_left _ _).trans (dist_le_pi_dist (fun j => (χ0 x j).2) (fun j => (χ0 x' j).2) j)
  · refine le_trans ?_ ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _))
    exact (le_max_right _ _).trans (dist_le_pi_dist (fun j => (χ0 x j).2) (fun j => (χ0 x' j).2) j)

theorem norm_partitionOfUnity_le_one {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ) (a : Fin 𝒜.numCharts) (q : X) : ‖χ a q‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hχ.nonneg a q), ← hχ.sum_eq_one q]
  exact Finset.single_le_sum (fun b _ => hχ.nonneg b q) (Finset.mem_univ a)

theorem isSmoothSection_of_mem_smoothSections {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} {u : 𝒜.LocalFamily W}
    (h : u ∈ κ.smoothSections) : κ.IsSmoothSection u := h.1

theorem exists_dist_chartIntegral_le_mul_dist [Fact AtlasPropertiesHold] [Fact HasSmoothOperations] (hS : StandingHypotheses 𝒟) (p : ThickeningChoice 𝒜 r s V) {ε₀ : ℝ} {k d n : ℕ}
    {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite} {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts}
    {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s} {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace}
    {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s} {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}
    (hF : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x₀ : StandardInnerSpace d} (hx₀ : x₀ ∈ D)
    {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ) (a : Fin 𝒜.numCharts) (i : Fin k) :
    ∃ L, ∀ x ∈ D ∩ ball x₀ 1, ∀ x' ∈ D ∩ ball x₀ 1,
      dist (∫ y in 𝒜.chartTarget a, χ a ((𝒜.chart a).symm y) * ⟪((z x).stabilizedSection (B₀.metric 𝒟.metric)).1 a y, (χ0 x i).1 a y⟫ *
          ((B₀.metric 𝒟.metric (z x).time).frame a).volumeDensity y)
        (∫ y in 𝒜.chartTarget a, χ a ((𝒜.chart a).symm y) * ⟪((z x').stabilizedSection (B₀.metric 𝒟.metric)).1 a y, (χ0 x' i).1 a y⟫ *
          ((B₀.metric 𝒟.metric (z x').time).frame a).volumeDensity y) ≤ L * dist x x' := by
  set S := D ∩ ball x₀ 1 with hSdef
  obtain ⟨Cf, hCf⟩ := hF.exists_dist_le_mul_dist_finiteData
  obtain ⟨hτ, -⟩ := dist_le_mul_dist_components_of_prod hCf
  have hτS : ∀ x ∈ S, ∀ x' ∈ S, |(z x).time - (z x').time| ≤ Cf * dist x x' :=
    fun x hx x' hx' => hτ x hx.1 x' hx'.1
  have hR : ∀ x ∈ S, |(z x).time - (z x₀).time| ≤ Cf := fun x hx =>
    (hτ x hx.1 x₀ hx₀).trans (mul_le_of_le_one_right Cf.2 (le_of_lt hx.2))
  have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  have hUm : MeasurableSet (𝒜.chartTarget a) := hU.measurableSet
  obtain ⟨hKc, hKU⟩ := ((Fact.out (p := AtlasPropertiesHold)) 𝒜).isCompact_image_chart a (tsupport (χ a)) (isClosed_tsupport _)
    (hχ.tsupport_subset a)
  set K := 𝒜.chart a '' tsupport (χ a) with hKdef
  have hE : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (fun t => (𝒟.metric t).frame a) z.1 z.2) ((univ : Set ℝ) ×ˢ 𝒜.chartTarget a) :=
    𝒟.isSmoothFamily_metric a
  have hinv : ∀ t, ∀ y ∈ 𝒜.chartTarget a, ((fun t => (𝒟.metric t).frame a) t y).IsInvertible :=
    fun t y hy => ((𝒟.metric t).frame_isSmoothOn a).isInvertible y hy
  have adm₀ := hadm x₀ hx₀
  have sA : ContDiffOn ℝ ∞ ((z x₀).configuration.potential a) (𝒜.chartTarget a) := adm₀.isSolution.isSmoothConfiguration.isConnection.smooth a
  have sΦ : ContDiffOn ℝ ∞ ((z x₀).configuration.matterField a) (𝒜.chartTarget a) := adm₀.isSolution.isSmoothConfiguration.isSmoothSection.1 a
  have sχ : ContDiffOn ℝ ∞ ((χ0 x₀ i).1 a) (𝒜.chartTarget a) := (isSmoothSection_of_mem_smoothSections (adm₀.component_mem i).1.1).1 a
  have hA := IsBoundedAndNormSubLeMulDist.of_iteratedFDerivTwoDistBoundedOnCompacts (hF.base_iteratedFDerivTwoDistBounded a).1 hKc hKU hx₀ (sA.continuousOn.mono hKU)
    ((sA.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  have hΦ := IsBoundedAndNormSubLeMulDist.of_iteratedFDerivTwoDistBoundedOnCompacts (hF.base_iteratedFDerivTwoDistBounded a).2.1 hKc hKU hx₀ (sΦ.continuousOn.mono hKU)
    ((sΦ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  have hχ0 := IsBoundedAndNormSubLeMulDist.of_iteratedFDerivTwoDistBoundedOnCompacts ((hF.base_iteratedFDerivTwoDistBounded a).2.2 i) hKc hKU hx₀ (sχ.continuousOn.mono hKU)
    ((sχ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  have hD := isBoundedAndNormSubLeMulDist_chiralOperator P hU hE hinv hKc hKU hτS hR hA.1 hΦ.1 hΦ.2
  have hvol := (isBoundedAndNormSubLeMulDist_frame hU hE hinv hKc hKU hτS hR).2.2
  have hh : IsBoundedAndNormSubLeMulDist S K (fun _ y => χ a ((𝒜.chart a).symm y)) := IsBoundedAndNormSubLeMulDist.const _ 1 fun y _ => norm_partitionOfUnity_le_one hχ a _
  set F : StandardInnerSpace d → RealFourSpace → ℝ := fun x y => χ a ((𝒜.chart a).symm y) * ⟪((z x).stabilizedSection (B₀.metric 𝒟.metric)).1 a y, (χ0 x i).1 a y⟫ *
          ((B₀.metric 𝒟.metric (z x).time).frame a).volumeDensity y with hFdef
  have hall : IsBoundedAndNormSubLeMulDist S K F := (IsBoundedAndNormSubLeMulDist.mul (IsBoundedAndNormSubLeMulDist.mul hh (IsBoundedAndNormSubLeMulDist.inner hD hχ0.1)) hvol).congr_of_eqOn fun x _ y hy => by
    simp only [hFdef, StabilizedConfiguration.stabilizedSection, FiniteAtlas.indicatorTarget, indicator_of_mem (hKU hy)]
    rfl
  obtain ⟨M₁, Lb, hM₁, hLb, hb⟩ := hall
  have hzero : ∀ x, ∀ y ∈ 𝒜.chartTarget a, y ∉ K → F x y = 0 := by
    intro x y hy hyK
    have : χ a ((𝒜.chart a).symm y) = 0 := by
      by_contra hne
      exact hyK ⟨_, subset_tsupport _ hne, (𝒜.chart a).right_inv hy⟩
    simp [hFdef, this]
  have hKf : (volume.restrict (𝒜.chartTarget a)) K < ⊤ :=
    lt_of_le_of_lt (Measure.restrict_apply_le _ _) hKc.measure_lt_top
  have hcont : ∀ x ∈ S, ContinuousOn (F x) (𝒜.chartTarget a) := by
    intro x hx
    have okx := hadm x hx.1
    have hchiral := ((Fact.out (p := HasSmoothOperations)) ((B₀.metric 𝒟.metric) (z x).time) (𝒟.coupling (z x).time) hS.isAdmissible).isSmoothSection_chiralOperator okx.isSolution.isSmoothConfiguration.isConnection
      okx.isSolution.isSmoothConfiguration.isSmoothSection
    have c1 : ContinuousOn (fun y => χ a ((𝒜.chart a).symm y)) (𝒜.chartTarget a) :=
      (hχ.contMDiff a).continuous.comp_continuousOn (𝒜.chart a).continuousOn_symm
    have c2 : ContinuousOn (fun y => ((z x).stabilizedSection (B₀.metric 𝒟.metric)).1 a y) (𝒜.chartTarget a) :=
      (hchiral.1 a).continuousOn.congr fun y hy => by simp only [StabilizedConfiguration.stabilizedSection, FiniteAtlas.indicatorTarget, indicator_of_mem hy]; rfl
    have c3 : ContinuousOn ((χ0 x i).1 a) (𝒜.chartTarget a) := ((isSmoothSection_of_mem_smoothSections (okx.component_mem i).1.1).1 a).continuousOn
    have c4 : ContinuousOn (fun y => ((B₀.metric 𝒟.metric (z x).time).frame a).volumeDensity y) (𝒜.chartTarget a) :=
      (contDiffOn_volumeDensity hU hE hinv).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy => ⟨mem_univ _, hy⟩
    exact (c1.mul (c2.inner c3)).mul c4
  have hint : ∀ x ∈ S, Integrable (F x) (volume.restrict (𝒜.chartTarget a)) := by
    intro x hx
    refine Integrable.mono' ((integrableOn_const (C := M₁) (hs := hKf.ne)).integrable_indicator
      hKc.measurableSet) ((hcont x hx).aestronglyMeasurable hUm) ?_
    filter_upwards [ae_restrict_mem hUm] with y hy
    by_cases hyK : y ∈ K
    · rw [indicator_of_mem hyK]; exact (hb x hx y hyK).1
    · rw [indicator_of_notMem hyK, hzero x y hy hyK, norm_zero]
  have h0 : ∀ x ∈ S, ∀ᵐ y ∂(volume.restrict (𝒜.chartTarget a)), y ∉ K → F x y = 0 := fun x _ => by
    filter_upwards [ae_restrict_mem hUm] with y hy hyK
    exact hzero x y hy hyK
  exact ⟨_, dist_integral_le_mul_measure_of_support (volume.restrict (𝒜.chartTarget a)) F S K hKc.measurableSet hKf Lb hint h0
    fun x hx x' hx' y hy => (hb x hx y hy).2 x' hx'⟩

end MonopoleEquations.SectionCoordsDistControl
