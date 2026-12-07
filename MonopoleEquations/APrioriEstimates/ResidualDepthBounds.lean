import MonopoleEquations.APrioriEstimates.ResidualBoundConstants
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalIntegralEstimate

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

namespace IntegralEstimateHypotheses
variable {S : ConformalStructureData B} {Ω Y : Set X} {ζ lam : X → ℝ} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)}
  {C j R K₁ W ε v δ₁ δ δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} {c : Configuration 𝒜 2 2 RepresentationSpace}
  (H : IntegralEstimateHypotheses S Ω Y ζ lam Xp C j R K₁ W ε v δ₁ δ δ₀ n c)
include H

theorem sqResidual_le_of_depth_lt [Fact SeedAndUnitaryGaugeReduction] {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    (hζ : ζ ((𝒜.chart a).symm x) ≠ 0) (hτ : S.depth ((𝒜.chart a).symm x) < j + 1) :
    S.sqResidual c a x ≤ 2 * ‖Xp a x (c.matterField a x)‖ ^ 2 + 8 * ε ^ 2 := by
  have hj := H.two_le_order
  have hρ : S.cutoff ((𝒜.chart a).symm x) = 1 :=
    (H.aPrioriHypotheses.quantitativeControl.seedCutoff_eventuallyEq_one _ (subset_tsupport _ hζ)).self_of_nhds
  have hl : lam ((𝒜.chart a).symm x) = 1 := H.aPrioriHypotheses.isCouplingBoost.eq_one_of_depth_le _ (by linarith)
  have hKV : ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x - unitSelfDualI‖ ≤ ε :=
    (H.aPrioriHypotheses.quantitativeControl.approx_logPotential_on_support a x ⟨hx, subset_tsupport _ hζ, H.mem_boundedDepthSet_of_depth_le (by linarith [H.level_add_ten_le_maxDepth])⟩).2.1
  have hs := H.isSolution.2 a x hx
  simp only [Pi.add_apply, Pi.zero_apply, ConformalStructureData.pinnedPerturbation] at hs
  exact residual_sq_le_of_isSolution H.tube hs (show 1 * S.cutoff ((𝒜.chart a).symm x) = 1 by rw [hρ]; ring) hl hKV

theorem norm_quarterTwistSelfDualCurvature_sub_le {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (hτ1 : -2 ≤ S.depth ((𝒜.chart a).symm x))
    (hτ2 : S.depth ((𝒜.chart a).symm x) ≤ R) : ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x - unitSelfDualI‖ ≤ ε := by
  have hζ : ζ ((𝒜.chart a).symm x) ≠ 0 := by rw [H.aPrioriHypotheses.quantitativeControl.cutoff_eq_one_of_depth_ge _ hτ1]; norm_num
  exact (H.aPrioriHypotheses.quantitativeControl.approx_logPotential_on_support a x ⟨hx, subset_tsupport _ hζ, H.mem_boundedDepthSet_of_depth_le hτ2⟩).2.1

theorem sqResidual_interpolated_le_of_depth_mem_Icc [Fact AtlasPropertiesHold] [Fact CutoffInterpolationResidualBound] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact CurvatureGaugeCovariant] [Fact GaugeInvarianceProperties]
    {c' : Configuration 𝒜 2 2 RepresentationSpace} {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace}
    (hugsol : ∀ a, IsUnitaryGaugeSolution (S.metric.frame a) (𝒜.chartTargetOver {p | 0 < S.depth p} a) (𝒜.localize S.conformalFactor a) (𝒜.localize lam a) (α a) (φ a))
    (hsmall : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a, ‖φ a x‖ < δ) (hcfg : S.metric.IsSmoothConfiguration c')
    (hloc : ∀ a, ((S.metric.localConfiguration c' a).restrict (𝒜.chartTargetOver {p | 0 < S.depth p} a)).IsLocallyGaugeEquivalent
        (fun y => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • α a y)
        fun y => firstRepBasePointAtOne + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • φ a y)
    {KZ : ℝ} (hKZ : 0 ≤ KZ)
    (hZ : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | 1 ≤ S.depth p ∧ S.depth p ≤ j + 3} a, ‖α a x‖ ≤ KZ)
    (hδP : δ₁ ≤ residualBoundScale) {cs : ℝ} (hcs0 : 0 ≤ cs) (hcs : ∀ t, |deriv Real.smoothTransition t| ≤ cs)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (hτ1 : j + 1 ≤ S.depth ((𝒜.chart a).symm x))
    (hτ2 : S.depth ((𝒜.chart a).symm x) ≤ j + 3) :
    S.sqResidual c' a x ≤ 3 * residualBoundConstant ^ 2 * (cs + KZ + 1) ^ 2 * (ε ^ 2 + ‖α a x‖ ^ 2 + ‖φ a x‖ ^ 2) := by
  have hj := H.two_le_order
  have hjR := H.level_add_ten_le_maxDepth
  have hxO : x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a := ⟨hx, show 0 < S.depth ((𝒜.chart a).symm x) by linarith⟩
  have hOU : 𝒜.chartTargetOver {p | 0 < S.depth p} a ⊆ 𝒜.chartTarget a := inter_subset_left
  have hok := localConfiguration_restrict_isSmooth (S := S) hcfg (a := a) ((finiteAtlas_properties 𝒜).isOpen_chartImage _ H.isOpen_setOf_depth_pos a) hOU
  obtain ⟨e1, e2⟩ := norms_eq_of_isLocallyGaugeEquivalent (𝒜.localize S.conformalFactor a) hok (hloc a) hxO
  dsimp only [LocalConfiguration.restrict, CompatibleMetric.localConfiguration] at e1 e2
  have hU : IsOpen (𝒜.chartTargetOver {p | 0 < S.depth p ∧ S.depth p < j + 4} a) :=
    (finiteAtlas_properties 𝒜).isOpen_chartImage _ (H.isOpen_setOf_depth_pos.inter (isOpen_lt H.continuous_depth continuous_const)) a
  have hxU : x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p ∧ S.depth p < j + 4} a :=
    ⟨hx, show 0 < S.depth ((𝒜.chart a).symm x) ∧ S.depth ((𝒜.chart a).symm x) < j + 4 from ⟨by linarith, by linarith⟩⟩
  have hUO : 𝒜.chartTargetOver {p | 0 < S.depth p ∧ S.depth p < j + 4} a ⊆ 𝒜.chartTargetOver {p | 0 < S.depth p} a :=
    fun y hy => ⟨hy.1, hy.2.1⟩
  have hUG := isUnitaryGaugeSolution_restrict (hugsol a) hU hUO (fun y hy => H.aPrioriHypotheses.isCouplingBoost.eq_one_of_depth_le _ (le_of_lt hy.2.2))
  have hsmc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => stepCutoff (j + 1) (S.depth p)) :=
    Real.smoothTransition.contDiff.comp_contMDiff (contMDiff_const.sub H.admissible.contMDiff_depth)
  have hχ : ContDiffOn ℝ ∞ (𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a)
      (𝒜.chartTargetOver {p | 0 < S.depth p ∧ S.depth p < j + 4} a) := ((finiteAtlas_properties 𝒜).isSmooth_localize hsmc a).mono inter_subset_left
  have hφ1 : ‖φ a x‖ ≤ 1 := by have := hsmall a x hxO; have := H.radius_le_pinnedRadius; have := H.pinnedRadius_le_one; linarith
  have hφP : ‖φ a x‖ ≤ residualBoundScale := by have := hsmall a x hxO; have := H.radius_le_pinnedRadius; linarith
  obtain ⟨-, hPR⟩ := (Fact.out : CutoffInterpolationResidualBound).choose_spec.2.choose_spec
  obtain ⟨hs, hw⟩ := hPR (S.metric.frame a) _ (𝒜.localize S.conformalFactor a) (α a) (φ a) _ hUG hχ x hxU hφP
    (stepCutoff_nonneg _ _) (stepCutoff_le_one _ _)
  have hd : DifferentiableAt ℝ (𝒜.localize S.depth a) x :=
    (((finiteAtlas_properties 𝒜).isSmooth_localize H.admissible.contMDiff_depth a).differentiableOn (by simp) x hx).differentiableAt
      (((finiteAtlas_properties 𝒜).isOpen_chartTarget a).mem_nhds hx)
  have hc : ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a) x‖ ≤ cs := by
    have h1 := norm_covariantDeriv_stepCutoff_comp_le (e := S.metric.frame a) hd (j + 1) hcs
    have h2 : ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize S.depth a) x‖ ≤ 1 :=
      H.aPrioriHypotheses.quantitativeControl.norm_deriv_depth_le_one a x ⟨hx, show -3 ≤ S.depth ((𝒜.chart a).symm x) ∧ S.depth ((𝒜.chart a).symm x) ≤ R from
        ⟨by linarith, by linarith⟩⟩
    exact h1.trans (by nlinarith [norm_nonneg (covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize S.depth a) x)])
  have hα := hZ a x ⟨hx, show 1 ≤ S.depth ((𝒜.chart a).symm x) ∧ S.depth ((𝒜.chart a).symm x) ≤ j + 3 from
    ⟨by linarith, hτ2⟩⟩
  have hKV := H.norm_quarterTwistSelfDualCurvature_sub_le hx (by linarith) (by linarith)
  have hr := sq_add_sq_le_of_product_bounds (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) residualBoundConstant_pos.le hcs0 hKZ hs hw hc hα hφ1 hKV
  simp only [ConformalStructureData.sqResidual]
  rw [← e1, ← e2]
  exact hr

theorem sqResidual_interpolated_le_seed_of_depth_gt [Fact AtlasPropertiesHold] [Fact SeedAndUnitaryGaugeReduction] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact CurvatureGaugeCovariant] [Fact GaugeInvarianceProperties]
    {c' : Configuration 𝒜 2 2 RepresentationSpace} {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace} (hcfg : S.metric.IsSmoothConfiguration c')
    (hloc : ∀ a, ((S.metric.localConfiguration c' a).restrict (𝒜.chartTargetOver {p | 0 < S.depth p} a)).IsLocallyGaugeEquivalent
        (fun y => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • α a y)
        fun y => firstRepBasePointAtOne + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • φ a y)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (hτ1 : j + 2 < S.depth ((𝒜.chart a).symm x))
    (hτ2 : S.depth ((𝒜.chart a).symm x) ≤ R) : S.sqResidual c' a x ≤ ε ^ 2 * ‖diagonalImagUnit‖ ^ 2 := by
  have hj := H.two_le_order
  have hV := (finiteAtlas_properties 𝒜).isOpen_chartImage {p | j + 2 < S.depth p} (isOpen_lt continuous_const H.continuous_depth) a
  have hok := localConfiguration_restrict_isSmooth (S := S) hcfg (a := a) hV inter_subset_left
  have hxV : x ∈ 𝒜.chartTargetOver {p | j + 2 < S.depth p} a := ⟨hx, hτ1⟩
  obtain ⟨e1, e2⟩ := norms_eq_of_isLocallyGaugeEquivalent (𝒜.localize S.conformalFactor a) hok (H.isLocallyGaugeEquivalent_seed_of_depth_gt hloc a) hxV
  dsimp only [LocalConfiguration.restrict, CompatibleMetric.localConfiguration] at e1 e2
  have hKV := H.norm_quarterTwistSelfDualCurvature_sub_le hx (by linarith) hτ2
  have hr := residual_sq_le_of_seedPotential (S.metric.frame_isSmoothOn a) ((finiteAtlas_properties 𝒜).isSmooth_localize H.admissible.contMDiff_conformalFactor a) hx hKV
  simp only [ConformalStructureData.sqResidual]
  rw [← e1, ← e2]
  exact hr

end IntegralEstimateHypotheses
end

end LocalIntegralEstimate
end MonopoleEquations
