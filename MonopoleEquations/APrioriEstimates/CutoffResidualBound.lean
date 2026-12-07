import MonopoleEquations.APrioriEstimates.ResidualDepthBounds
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

theorem cutoff_mul_sqResidual_le [Fact AtlasPropertiesHold] [Fact SeedAndUnitaryGaugeReduction] [Fact CutoffInterpolationResidualBound] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact CurvatureGaugeCovariant]
    [Fact GaugeInvarianceProperties] {c' : Configuration 𝒜 2 2 RepresentationSpace} {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace}
    (hugsol : ∀ a, IsUnitaryGaugeSolution (S.metric.frame a) (𝒜.chartTargetOver {p | 0 < S.depth p} a) (𝒜.localize S.conformalFactor a) (𝒜.localize lam a) (α a) (φ a))
    (hsmall : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a, ‖φ a x‖ < δ) (hcfg : S.metric.IsSmoothConfiguration c')
    (heq : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a x = 1 →
      c'.potential a x = c.potential a x ∧ c'.matterField a x = c.matterField a x)
    (hloc : ∀ a, ((S.metric.localConfiguration c' a).restrict (𝒜.chartTargetOver {p | 0 < S.depth p} a)).IsLocallyGaugeEquivalent
        (fun y => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • α a y)
        fun y => firstRepBasePointAtOne + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • φ a y)
    {KZ : ℝ} (hKZ : 0 ≤ KZ)
    (hZ : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | 1 ≤ S.depth p ∧ S.depth p ≤ j + 3} a, ‖α a x‖ ≤ KZ)
    (hδP : δ₁ ≤ residualBoundScale) {cs : ℝ} (hcs0 : 0 ≤ cs) (hcs : ∀ t, |deriv Real.smoothTransition t| ≤ cs)
    {om : X → ℝ} (hom : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ v, 𝒜.localize ζ a x ≠ 0 → ‖Xp a x v‖ ≤ 𝒜.localize om a x) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.localize (fun p => stepCutoff (j + 3) (S.depth p) * ζ p ^ 2) a x * S.sqResidual c' a x ≤
      2 * 𝒜.localize (fun p => om p ^ 2) a x +
      (8 + 3 * residualBoundConstant ^ 2 * (cs + KZ + 1) ^ 2 + ‖diagonalImagUnit‖ ^ 2) * ε ^ 2 * 𝒜.localize (fun p => stepCutoff (j + 3) (S.depth p)) a x +
      3 * residualBoundConstant ^ 2 * (cs + KZ + 1) ^ 2 * (𝒜.localize (fun p => smoothStepUp (j + 1) (S.depth p)) a x * S.unitaryGaugeNormSqDensity α φ a x) := by
  intro a x hx
  have hj := H.two_le_order
  have hjR := H.level_add_ten_le_maxDepth
  have hε0 := H.eps_nonneg
  set Q := 3 * residualBoundConstant ^ 2 * (cs + KZ + 1) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  show stepCutoff (j + 3) (S.depth ((𝒜.chart a).symm x)) * ζ ((𝒜.chart a).symm x) ^ 2 * S.sqResidual c' a x ≤
    2 * om ((𝒜.chart a).symm x) ^ 2 + (8 + Q + ‖diagonalImagUnit‖ ^ 2) * ε ^ 2 * stepCutoff (j + 3) (S.depth ((𝒜.chart a).symm x)) +
      Q * (smoothStepUp (j + 1) (S.depth ((𝒜.chart a).symm x)) * S.unitaryGaugeNormSqDensity α φ a x)
  have hχ0 := stepCutoff_nonneg (j + 3) (S.depth ((𝒜.chart a).symm x))
  obtain ⟨hζ0, hζ1⟩ := H.aPrioriHypotheses.quantitativeControl.cutoff_nonneg_and_le_one ((𝒜.chart a).symm x)
  have hres0 : 0 ≤ S.sqResidual c' a x := by unfold ConformalStructureData.sqResidual; positivity
  have hu20 : 0 ≤ S.unitaryGaugeNormSqDensity α φ a x := by unfold ConformalStructureData.unitaryGaugeNormSqDensity; positivity
  have hup0 := smoothStepUp_nonneg (j + 1) (S.depth ((𝒜.chart a).symm x))
  have hR2 : 0 ≤ Q * (smoothStepUp (j + 1) (S.depth ((𝒜.chart a).symm x)) * S.unitaryGaugeNormSqDensity α φ a x) := by positivity
  have hR3 : 0 ≤ 8 * ε ^ 2 * stepCutoff (j + 3) (S.depth ((𝒜.chart a).symm x)) := by positivity
  have hR4 : 0 ≤ 2 * om ((𝒜.chart a).symm x) ^ 2 := by positivity
  have hζ2 : ζ ((𝒜.chart a).symm x) ^ 2 ≤ 1 := by nlinarith
  set χ := stepCutoff (j + 3) (S.depth ((𝒜.chart a).symm x)) with hχdef
  have hsplit : (8 + Q + ‖diagonalImagUnit‖ ^ 2) * ε ^ 2 * χ = 8 * ε ^ 2 * χ + (Q + ‖diagonalImagUnit‖ ^ 2) * ε ^ 2 * χ := by ring
  have hsplit2 : (Q + ‖diagonalImagUnit‖ ^ 2) * ε ^ 2 * χ = Q * ε ^ 2 * χ + ‖diagonalImagUnit‖ ^ 2 * ε ^ 2 * χ := by ring
  have hQe : 0 ≤ Q * ε ^ 2 * χ := by positivity
  have hxe : 0 ≤ ‖diagonalImagUnit‖ ^ 2 * ε ^ 2 * χ := by positivity
  by_cases hζ : ζ ((𝒜.chart a).symm x) = 0
  · have : χ * ζ ((𝒜.chart a).symm x) ^ 2 * S.sqResidual c' a x = 0 := by rw [hζ]; ring
    linarith
  rcases le_or_gt (j + 4) (S.depth ((𝒜.chart a).symm x)) with h4 | h4
  · have h0 : χ = 0 := stepCutoff_eq_zero_of_add_one_le (by linarith)
    have : χ * ζ ((𝒜.chart a).symm x) ^ 2 * S.sqResidual c' a x = 0 := by rw [h0]; ring
    linarith
  rcases lt_or_ge (S.depth ((𝒜.chart a).symm x)) (j + 1) with h1 | h1
  · obtain ⟨hA, hΦ⟩ := H.eventuallyEq_potential_matterField_of_depth_lt heq hx h1
    rw [sqResidual_congr hA hΦ]
    have hb := H.sqResidual_le_of_depth_lt hx hζ h1
    have hw := hom a x hx (c.matterField a x) hζ
    have hw2 : ‖Xp a x (c.matterField a x)‖ ^ 2 ≤ om ((𝒜.chart a).symm x) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hw 2
    have hχ : χ = 1 := stepCutoff_eq_one_of_le (by linarith)
    have hres : 0 ≤ S.sqResidual c a x := by unfold ConformalStructureData.sqResidual; positivity
    have hl : χ * ζ ((𝒜.chart a).symm x) ^ 2 * S.sqResidual c a x ≤ S.sqResidual c a x := by
      rw [hχ, one_mul]; exact mul_le_of_le_one_left hres hζ2
    have h8 : 8 * ε ^ 2 * χ = 8 * ε ^ 2 := by rw [hχ, mul_one]
    linarith
  rcases le_or_gt (S.depth ((𝒜.chart a).symm x)) (j + 3) with h3 | h3
  · have hb := H.sqResidual_interpolated_le_of_depth_mem_Icc hugsol hsmall hcfg hloc hKZ hZ hδP hcs0 hcs hx h1 h3
    have hχ : χ = 1 := stepCutoff_eq_one_of_le h3
    have hup : smoothStepUp (j + 1) (S.depth ((𝒜.chart a).symm x)) = 1 := smoothStepUp_eq_one_of_le h1
    have hu2 : ‖α a x‖ ^ 2 + ‖φ a x‖ ^ 2 ≤ S.unitaryGaugeNormSqDensity α φ a x := by
      unfold ConformalStructureData.unitaryGaugeNormSqDensity; nlinarith [sq_nonneg ‖seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a) x‖]
    have hl : χ * ζ ((𝒜.chart a).symm x) ^ 2 * S.sqResidual c' a x ≤ S.sqResidual c' a x := by
      rw [hχ, one_mul]; exact mul_le_of_le_one_left hres0 hζ2
    have hq : Q * (ε ^ 2 + ‖α a x‖ ^ 2 + ‖φ a x‖ ^ 2) ≤ Q * ε ^ 2 * χ +
        Q * (smoothStepUp (j + 1) (S.depth ((𝒜.chart a).symm x)) * S.unitaryGaugeNormSqDensity α φ a x) := by
      rw [hχ, hup, mul_one, one_mul, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hQ0
    linarith
  · have hb := H.sqResidual_interpolated_le_seed_of_depth_gt (α := α) (φ := φ) hcfg hloc hx (by linarith) (by linarith)
    have hζ1' : ζ ((𝒜.chart a).symm x) = 1 := H.aPrioriHypotheses.quantitativeControl.cutoff_eq_one_of_depth_ge _ (by linarith)
    have hl : χ * ζ ((𝒜.chart a).symm x) ^ 2 * S.sqResidual c' a x ≤ ‖diagonalImagUnit‖ ^ 2 * ε ^ 2 * χ := by
      rw [hζ1', one_pow, mul_one]
      calc χ * S.sqResidual c' a x ≤ χ * (ε ^ 2 * ‖diagonalImagUnit‖ ^ 2) := mul_le_mul_of_nonneg_left hb hχ0
        _ = ‖diagonalImagUnit‖ ^ 2 * ε ^ 2 * χ := by ring
    linarith

end IntegralEstimateHypotheses
end

end LocalIntegralEstimate
end MonopoleEquations
