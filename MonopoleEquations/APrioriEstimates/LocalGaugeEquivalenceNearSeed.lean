import MonopoleEquations.APrioriEstimates.IntegralEstimateHypotheses
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalIntegralEstimate

theorem isLocallyGaugeEquivalent_restrict_of_eqOn {D : LocalConfiguration 2 2 RepresentationSpace} {A' A'' : GaugePotential 2 2} {Ψ' Ψ'' : RealFourSpace → RepresentationSpace} {V : Set RealFourSpace}
    (hl : D.IsLocallyGaugeEquivalent A' Ψ') (hV : IsOpen V) (hVU : V ⊆ D.domain) (hA : ∀ z ∈ V, A' z = A'' z)
    (hΨ : ∀ z ∈ V, Ψ' z = Ψ'' z) : (D.restrict V).IsLocallyGaugeEquivalent A'' Ψ'' := by
  intro y hy
  obtain ⟨r, hr, g, hb, hu, he⟩ := hl y (hVU hy)
  obtain ⟨r₀, hr₀, hb₀⟩ := Metric.isOpen_iff.1 hV y hy
  refine ⟨min r r₀, lt_min hr hr₀, g, (ball_subset_ball (min_le_right _ _)).trans hb₀,
    LocalUnitaryGauge.isSmoothUnitaryOn_mono hu (ball_subset_ball (min_le_left _ _)), fun z hz => ?_⟩
  have hz1 : z ∈ ball y r := ball_subset_ball (min_le_left _ _) hz
  have hz2 : z ∈ V := hb₀ (ball_subset_ball (min_le_right _ _) hz)
  obtain ⟨e1, e2⟩ := he z hz1
  exact ⟨e1.trans (hA z hz2), e2.trans (hΨ z hz2)⟩

theorem tsupport_subset_tsupport_of_ne_zero {X : Type} [TopologicalSpace X] {f g : X → ℝ} (h : ∀ p, f p ≠ 0 → g p ≠ 0) :
    tsupport f ⊆ tsupport g := closure_mono fun p hp => h p hp

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem localConfiguration_restrict_isSmooth {S : ConformalStructureData B} {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) {a : Fin 𝒜.numCharts} {V : Set RealFourSpace}
    (hV : IsOpen V) (hVU : V ⊆ 𝒜.chartTarget a) : ((S.metric.localConfiguration c a).restrict V).IsSmooth :=
  ⟨LocalUnitaryGauge.isSmoothOn_mono (S.metric.frame_isSmoothOn a) hV hVU, (hc.isConnection.smooth a).mono hVU, (hc.isSmoothSection.1 a).mono hVU⟩

theorem localDefectDensity_nonneg [Fact SeedOrbitPolynomialBound] (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    0 ≤ S.localDefectDensity c a x := by
  have := (Fact.out : SeedOrbitPolynomialBound).2.2.1 (c.matterField a x)
  unfold ConformalStructureData.localDefectDensity defectDensity; positivity

namespace IntegralEstimateHypotheses
variable {S : ConformalStructureData B} {Ω Y : Set X} {ζ lam : X → ℝ} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)}
  {C j R K₁ W ε v δ₁ δ δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} {c : Configuration 𝒜 2 2 RepresentationSpace}
  (H : IntegralEstimateHypotheses S Ω Y ζ lam Xp C j R K₁ W ε v δ₁ δ δ₀ n c)
include H

theorem eventuallyEq_potential_matterField_of_depth_lt [Fact AtlasPropertiesHold] {c' : Configuration 𝒜 2 2 RepresentationSpace}
    (heq : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a x = 1 →
      c'.potential a x = c.potential a x ∧ c'.matterField a x = c.matterField a x)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (hτ : S.depth ((𝒜.chart a).symm x) < j + 1) :
    c'.potential a =ᶠ[𝓝 x] c.potential a ∧ c'.matterField a =ᶠ[𝓝 x] c.matterField a := by
  have hV := (finiteAtlas_properties 𝒜).isOpen_chartImage {p | S.depth p < j + 1} (isOpen_lt H.continuous_depth continuous_const) a
  have hxV : x ∈ 𝒜.chartTargetOver {p | S.depth p < j + 1} a := ⟨hx, hτ⟩
  have h : ∀ y ∈ 𝒜.chartTargetOver {p | S.depth p < j + 1} a, c'.potential a y = c.potential a y ∧ c'.matterField a y = c.matterField a y :=
    fun y hy => heq a y hy.1 (stepCutoff_eq_one_of_le (le_of_lt (show S.depth ((𝒜.chart a).symm y) < j + 1 from hy.2)))
  exact ⟨Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy => (h y hy).1,
    Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy => (h y hy).2⟩

theorem isLocallyGaugeEquivalent_seed_of_depth_gt [Fact AtlasPropertiesHold] {c' : Configuration 𝒜 2 2 RepresentationSpace} {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace}
    (hloc : ∀ a, ((S.metric.localConfiguration c' a).restrict (𝒜.chartTargetOver {p | 0 < S.depth p} a)).IsLocallyGaugeEquivalent
        (fun y => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • α a y)
        fun y => firstRepBasePointAtOne + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • φ a y) (a : Fin 𝒜.numCharts) :
    ((S.metric.localConfiguration c' a).restrict (𝒜.chartTargetOver {p | j + 2 < S.depth p} a)).IsLocallyGaugeEquivalent
      (seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a)) fun _ => firstRepBasePointAtOne := by
  have hV := (finiteAtlas_properties 𝒜).isOpen_chartImage {p | j + 2 < S.depth p} (isOpen_lt continuous_const H.continuous_depth) a
  have hj := H.two_le_order
  have hz0 : ∀ z ∈ 𝒜.chartTargetOver {p | j + 2 < S.depth p} a, 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a z = 0 :=
    fun z hz => stepCutoff_eq_zero_of_add_one_le (le_of_lt (show j + 2 < S.depth ((𝒜.chart a).symm z) from hz.2) |>.trans' (by linarith))
  have hsub : 𝒜.chartTargetOver {p | j + 2 < S.depth p} a ⊆ 𝒜.chartTargetOver {p | 0 < S.depth p} a := fun z hz =>
    ⟨hz.1, show 0 < S.depth ((𝒜.chart a).symm z) by
      have : j + 2 < S.depth ((𝒜.chart a).symm z) := hz.2; linarith⟩
  have h := isLocallyGaugeEquivalent_restrict_of_eqOn (D := (S.metric.localConfiguration c' a).restrict (𝒜.chartTargetOver {p | 0 < S.depth p} a)) (hloc a) hV hsub
    (A'' := seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a)) (Ψ'' := fun _ => firstRepBasePointAtOne)
    (fun z hz => by simp [hz0 z hz]) (fun z hz => by simp [hz0 z hz])
  exact h

theorem norm_matterField_selfDualFieldStrength_le_max [Fact AtlasPropertiesHold] [Fact LocalUnitaryGaugeExistsUnique] {c' : Configuration 𝒜 2 2 RepresentationSpace} {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace}
    {K0 : ℝ} (hC0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K0 ∧
      ((𝒜.chart a).symm x ∈ Y → 𝒜.localize lam a x = 1 → ‖selfDualFieldStrength (S.metric.frame a) (c.potential a) x‖ ≤ K0))
    (hcfg : S.metric.IsSmoothConfiguration c')
    (heq : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a x = 1 →
      c'.potential a x = c.potential a x ∧ c'.matterField a x = c.matterField a x)
    (hloc : ∀ a, ((S.metric.localConfiguration c' a).restrict (𝒜.chartTargetOver {p | 0 < S.depth p} a)).IsLocallyGaugeEquivalent
        (fun y => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • α a y)
        fun y => firstRepBasePointAtOne + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • φ a y)
    (hsmall : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a, ‖φ a x‖ < δ) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c'.matterField a x‖ ≤ max K0 (‖firstRepBasePointAtOne‖ + 1) ∧
      (𝒜.localize ζ a x ≠ 1 → ‖selfDualFieldStrength (S.metric.frame a) (c'.potential a) x‖ ≤ max K0 (‖firstRepBasePointAtOne‖ + 1)) := by
  intro a x hx
  have hj := H.two_le_order
  rcases lt_or_ge (S.depth ((𝒜.chart a).symm x)) (j + 1) with hτ | hτ
  · obtain ⟨hA, hΦ⟩ := H.eventuallyEq_potential_matterField_of_depth_lt heq hx hτ
    refine ⟨by rw [hΦ.self_of_nhds]; exact (hC0 a x hx).1.trans (le_max_left _ _), fun hζ => ?_⟩
    have hτ2 : S.depth ((𝒜.chart a).symm x) < -2 := by
      by_contra h; exact hζ (H.aPrioriHypotheses.quantitativeControl.cutoff_eq_one_of_depth_ge _ (not_lt.1 h))
    have hF : selfDualFieldStrength (S.metric.frame a) (c'.potential a) x = selfDualFieldStrength (S.metric.frame a) (c.potential a) x := by
      unfold selfDualFieldStrength; rw [LocalUnitaryGauge.fieldStrength_congr _ hA]
    rw [hF]
    exact ((hC0 a x hx).2 (H.mem_boundedDepthSet_of_depth_le (by linarith [H.level_add_ten_le_maxDepth]))
      (H.aPrioriHypotheses.isCouplingBoost.eq_one_of_depth_le _ (by linarith))).trans (le_max_left _ _)
  · have hxO : x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a := ⟨hx, show 0 < S.depth ((𝒜.chart a).symm x) by linarith⟩
    have hOU : 𝒜.chartTargetOver {p | 0 < S.depth p} a ⊆ 𝒜.chartTarget a := inter_subset_left
    have hok := localConfiguration_restrict_isSmooth (S := S) hcfg (a := a) ((finiteAtlas_properties 𝒜).isOpen_chartImage _ H.isOpen_setOf_depth_pos a) hOU
    have hf : ContDiffOn ℝ ∞ (𝒜.localize S.conformalFactor a) (𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' {p | 0 < S.depth p}) :=
      ((finiteAtlas_properties 𝒜).isSmooth_localize H.admissible.contMDiff_conformalFactor a).mono hOU
    obtain ⟨-, -, h3⟩ := (Fact.out : LocalUnitaryGaugeExistsUnique) δ₀ n H.tube _ _ hok hf
    obtain ⟨-, -, h4⟩ := h3 _ _ (hloc a)
    have hn := (h4 x hxO).2.1
    refine ⟨?_, fun hζ => absurd (H.aPrioriHypotheses.quantitativeControl.cutoff_eq_one_of_depth_ge _ (by linarith)) hζ⟩
    have e1 : ‖c'.matterField a x‖ = ‖firstRepBasePointAtOne + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a x • φ a x‖ := hn.symm
    rw [e1]
    refine le_trans (norm_add_le _ _) (le_trans ?_ (le_max_right _ _))
    rw [norm_smul]
    have h1 : ‖𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a x‖ ≤ 1 := by
      show |stepCutoff (j + 1) (S.depth ((𝒜.chart a).symm x))| ≤ 1
      rw [abs_of_nonneg (stepCutoff_nonneg _ _)]; exact stepCutoff_le_one _ _
    have h2 : ‖φ a x‖ ≤ 1 := by
      have := hsmall a x hxO; have := H.radius_le_pinnedRadius; have := H.pinnedRadius_le_one; linarith
    have := mul_le_one₀ h1 (norm_nonneg _) h2
    linarith

end IntegralEstimateHypotheses
end

end LocalIntegralEstimate
end MonopoleEquations
