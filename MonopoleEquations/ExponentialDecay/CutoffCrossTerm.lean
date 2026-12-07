import MonopoleEquations.ExponentialDecay.SeedAsymptoticSolution
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LogarithmicCutoffEstimates
open PlanarFieldEquations

theorem warpedCurrent_eq_crossTerm_sub_of_norm_lt_two [Fact SpinorNormSqWeightedDivGradFormula] [Fact InterpolatedMetricFamilyProperties] {t₀ t' τ C R : ℝ} {c : ℂ → FieldSpace} (h : SeedAsymptoticSolution t₀ t' τ c R C)
    {z : ℂ} (hz : z ∈ puncturedPlane) (h2 : ‖z‖ < 2) :
    warpedCurrentRe t₀ t' τ c z = crossTermRe t₀ t' τ c z - (warpedMetric τ).fiberWarpProduct z * derivAlongReal (spinorNormSq c) z ∧
      warpedCurrentIm t₀ t' τ c z = crossTermIm t₀ t' τ c z - (warpedMetric τ).fiberWarpProduct z * derivAlongImag (spinorNormSq c) z := by
  obtain ⟨hsm, -⟩ := warpedMetric_isSmoothPositiveOn_and_eq_cosh h.param_mem_Icc
  have hsm2 : (warpedMetric τ).IsSmoothPositiveOn (puncturedPlane ∩ ball 0 2) := ⟨isOpen_puncturedPlane.inter isOpen_ball,
    hsm.contDiffOn_logConformalFactor.mono Set.inter_subset_left, hsm.contDiffOn_firstFiberWarp.mono Set.inter_subset_left,
    hsm.contDiffOn_secondFiberWarp.mono Set.inter_subset_left, fun z hz => hsm.fiberWarps_pos z hz.1⟩
  have hz2 : z ∈ puncturedPlane ∩ ball 0 2 := ⟨hz, mem_ball_zero_iff.2 h2⟩
  obtain ⟨-, h0, h2'⟩ := (Fact.out : SpinorNormSqWeightedDivGradFormula) (warpedMetric τ) (puncturedPlane ∩ ball 0 2) hsm2 t₀ t' c
    (h.contDiffOn.mono Set.inter_subset_left) (fun y hy => h.fieldEquations_eq_zero y hy.1 (mem_ball_zero_iff.1 hy.2)) z hz2
  constructor
  · simp only [warpedCurrentRe, sumOfSquaresCurrentRe, crossTermRe]
    rw [show spinorNormSq c = fun x => ‖spinorField c x‖ ^ 2 from rfl]
    rw [show 2 * (warpedMetric τ).fiberWarpProduct z * Real.exp ((warpedMetric τ).logConformalFactor z) * spinorCurrent (doubletCouplings t₀ t') (warpedMetric τ) c 0 z =
      2 * (warpedMetric τ).fiberWarpProduct z * (Real.exp ((warpedMetric τ).logConformalFactor z) * spinorCurrent (doubletCouplings t₀ t') (warpedMetric τ) c 0 z) by ring, h0]
    ring
  · simp only [warpedCurrentIm, sumOfSquaresCurrentIm, crossTermIm]
    rw [show spinorNormSq c = fun x => ‖spinorField c x‖ ^ 2 from rfl]
    rw [show 2 * (warpedMetric τ).fiberWarpProduct z * Real.exp ((warpedMetric τ).logConformalFactor z) * spinorCurrent (doubletCouplings t₀ t') (warpedMetric τ) c 2 z =
      2 * (warpedMetric τ).fiberWarpProduct z * (Real.exp ((warpedMetric τ).logConformalFactor z) * spinorCurrent (doubletCouplings t₀ t') (warpedMetric τ) c 2 z) by ring, h2']
    ring

theorem adjointCovDerivAngular_secondFiberPotential_eq {m : WarpedMetric} {c : ℂ → FieldSpace} {z : ℂ} (hQ : DifferentiableAt ℝ m.secondFiberWarp z)
    (ha : DifferentiableAt ℝ (secondFiberPotential c) z) :
    z.re • adjointCovDerivIm m c (weightedSecondFiberPotential m c) z - z.im • adjointCovDerivRe m c (weightedSecondFiberPotential m c) z =
      m.secondFiberWarp z • adjointCovDerivAngular m c (secondFiberPotential c) z + (z.re * derivAlongImag m.secondFiberWarp z - z.im * derivAlongReal m.secondFiberWarp z) • secondFiberPotential c z := by
  have h := derivAlong_smul hQ ha
  have e : weightedSecondFiberPotential m c = fun y => m.secondFiberWarp y • secondFiberPotential c y := rfl
  simp only [adjointCovDerivIm, adjointCovDerivRe, adjointCovDerivAngular, e, h.1, h.2, map_smul]
  module

theorem mul_couplingWeightedInner_sub_mul (t : GaugeFactor 2 2 → ℝ) (ξ η η' : GaugeAlgebra) (a b : ℝ) :
    a * couplingWeightedInner t ξ η - b * couplingWeightedInner t ξ η' = couplingWeightedInner t ξ (a • η - b • η') := by
  simp only [couplingWeightedInner, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem exists_abs_couplingWeightedInner_le (t : GaugeFactor 2 2 → ℝ) : ∃ K, 0 ≤ K ∧ ∀ ξ η : GaugeAlgebra, |couplingWeightedInner t ξ η| ≤ K * ‖ξ‖ * ‖η‖ := by
  refine ⟨∑ α : GaugeAlgebraBasisIndex 2 2, |(t α.factor)⁻¹|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun ξ η => ?_⟩
  unfold couplingWeightedInner
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [div_eq_mul_inv, abs_mul, abs_mul]
  have h1 : |ξ α| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ α
  have h2 : |η α| ≤ ‖η‖ := by simpa using PiLp.norm_apply_le η α
  have h3 := abs_nonneg (t α.factor)⁻¹
  calc |ξ α| * |η α| * |(t α.factor)⁻¹| ≤ ‖ξ‖ * ‖η‖ * |(t α.factor)⁻¹| := by gcongr
    _ = |(t α.factor)⁻¹| * ‖ξ‖ * ‖η‖ := by ring

def cutoffCrossTerm (t₀ t' τ : ℝ) (c : ℂ → FieldSpace) (L : ℝ) (z : ℂ) : ℝ :=
  logCutoffGradFactor L z * (4 * couplingWeightedInner (doubletCouplings t₀ t') (weightedFirstFiberPotential (warpedMetric τ) c z) ((warpedMetric τ).secondFiberWarp z • adjointCovDerivAngular (warpedMetric τ) c (secondFiberPotential c) z +
    (z.re * derivAlongImag (warpedMetric τ).secondFiberWarp z - z.im * derivAlongReal (warpedMetric τ).secondFiberWarp z) • secondFiberPotential c z)) - logCutoffGradRe L z * seedCurrentRe z
def warpProductCutoffTerm (τ L : ℝ) (z : ℂ) : ℝ :=
  logCutoffGradRe L z * derivAlongReal (warpedMetric τ).fiberWarpProduct z + logCutoffGradIm L z * derivAlongImag (warpedMetric τ).fiberWarpProduct z + (warpedMetric τ).fiberWarpProduct z * logCutoffSecondDerivTerm L z

theorem logCutoffGrad_mul_current_eq_cutoffCrossTerm_sub [Fact SpinorNormSqWeightedDivGradFormula] [Fact InterpolatedMetricFamilyProperties] {t₀ t' τ C R L : ℝ} {c : ℂ → FieldSpace}
    (h : SeedAsymptoticSolution t₀ t' τ c R C) (hL : 0 < L) {z : ℂ} (hz : z ∈ puncturedPlane) :
    logCutoffGradRe L z * relativeCurrentRe t₀ t' τ c z + logCutoffGradIm L z * warpedCurrentIm t₀ t' τ c z = cutoffCrossTerm t₀ t' τ c L z -
      (warpedMetric τ).fiberWarpProduct z * (logCutoffGradRe L z * derivAlongReal (spinorNormSq c) z + logCutoffGradIm L z * derivAlongImag (spinorNormSq c) z) := by
  by_cases h2 : ‖z‖ < 2
  · obtain ⟨e1, e2⟩ := warpedCurrent_eq_crossTerm_sub_of_norm_lt_two h hz h2
    obtain ⟨-, -, hQ, -, -⟩ := warpedMetric_isSmoothPositiveOn_and_eq_cosh h.param_mem_Icc
    have e := mul_couplingWeightedInner_sub_mul (doubletCouplings t₀ t') (weightedFirstFiberPotential (warpedMetric τ) c z) (adjointCovDerivIm (warpedMetric τ) c (weightedSecondFiberPotential (warpedMetric τ) c) z)
      (adjointCovDerivRe (warpedMetric τ) c (weightedSecondFiberPotential (warpedMetric τ) c) z) z.re z.im
    rw [adjointCovDerivAngular_secondFiberPotential_eq (hQ.differentiable (by simp) z) (differentiableAt_of_contDiffOn_puncturedPlane (contDiffOn_secondFiberPotential h.contDiffOn) hz)] at e
    simp only [cutoffCrossTerm, logCutoffGradRe, logCutoffGradIm, relativeCurrentRe, e1, e2, crossTermRe, crossTermIm]
    linear_combination (4 * logCutoffGradFactor L z) * e
  · have hk : logCutoffGradFactor L z = 0 := (logCutoffGradFactor_eq_zero_off_annulus hL (Or.inr (by
      have : Real.exp (-L) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      linarith))).1
    simp [cutoffCrossTerm, logCutoffGradRe, logCutoffGradIm, hk]

end LogarithmicCutoffEstimates
end MonopoleEquations
