import MonopoleEquations.APrioriEstimates.LocalGaugeEquivalenceNearSeed
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalIntegralEstimate

def residualBoundScale [Fact CutoffInterpolationResidualBound] : ℝ := (Fact.out : CutoffInterpolationResidualBound).choose
def residualBoundConstant [Fact CutoffInterpolationResidualBound] : ℝ := (Fact.out : CutoffInterpolationResidualBound).choose_spec.2.choose
theorem residualBoundScale_pos [Fact CutoffInterpolationResidualBound] : 0 < residualBoundScale := (Fact.out : CutoffInterpolationResidualBound).choose_spec.1
theorem residualBoundConstant_pos [Fact CutoffInterpolationResidualBound] : 0 < residualBoundConstant := (Fact.out : CutoffInterpolationResidualBound).choose_spec.2.choose_spec.1

theorem isUnitaryGaugeSolution_restrict {e : Frame} {U V : Set RealFourSpace} {f lam : RealFourSpace → ℝ} {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace}
    (h : IsUnitaryGaugeSolution e V f lam a φ) (hU : IsOpen U) (hUV : U ⊆ V) (hl : ∀ x ∈ U, lam x = 1) :
    IsUnitaryGaugeSolution e U f (fun _ => 1) a φ :=
  ⟨⟨LocalUnitaryGauge.isSmoothOn_mono h.isUnitaryGauge.frame_isSmoothOn hU hUV, h.isUnitaryGauge.contDiffOn_f.mono hUV, h.isUnitaryGauge.contDiffOn_potential.mono hUV, h.isUnitaryGauge.contDiffOn_spinor.mono hUV,
    fun x hx => h.isUnitaryGauge.mem_normalSlice x (hUV hx)⟩, fun _ _ => le_rfl, fun x hx => h.principalSymbol_eq_zero x (hUV hx),
    fun x hx b => by simpa [hl x hx] using h.selfDualFieldStrength_eq x (hUV hx) b⟩

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem localDefectDensity_congr {S : ConformalStructureData B} {c c' : Configuration 𝒜 2 2 RepresentationSpace} {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hA : c'.potential a =ᶠ[𝓝 x] c.potential a) (hΦ : c'.matterField a =ᶠ[𝓝 x] c.matterField a) : S.localDefectDensity c' a x = S.localDefectDensity c a x := by
  simp only [ConformalStructureData.localDefectDensity, defectDensity]
  rw [LocalUnitaryGauge.twistedCovariantDeriv_congr _ _ hA hΦ, hΦ.self_of_nhds]
  unfold antiSelfDualFieldStrength; rw [LocalUnitaryGauge.fieldStrength_congr _ hA]
theorem antiSelfDualFieldStrengthSq_congr {S : ConformalStructureData B} {c c' : Configuration 𝒜 2 2 RepresentationSpace} {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hA : c'.potential a =ᶠ[𝓝 x] c.potential a) : S.antiSelfDualFieldStrengthSq c' a x = S.antiSelfDualFieldStrengthSq c a x := by
  simp only [ConformalStructureData.antiSelfDualFieldStrengthSq]; unfold antiSelfDualFieldStrength; rw [LocalUnitaryGauge.fieldStrength_congr _ hA]
theorem sqResidual_congr {S : ConformalStructureData B} {c c' : Configuration 𝒜 2 2 RepresentationSpace} {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hA : c'.potential a =ᶠ[𝓝 x] c.potential a) (hΦ : c'.matterField a =ᶠ[𝓝 x] c.matterField a) : S.sqResidual c' a x = S.sqResidual c a x := by
  simp only [ConformalStructureData.sqResidual]
  rw [LocalUnitaryGauge.twistedCovariantDeriv_congr _ _ hA hΦ, LocalUnitaryGauge.weightedDensity_congr bifundamentalDoubletFirstRep firstRepCouplings _ hA hΦ]

theorem frameGeometry_integralProperties [h : Fact IntegralPropertiesHold] (S : ConformalStructureData B) : S.metric.frameGeometry.IntegralProperties := h.out S.metric.frameGeometry

namespace IntegralEstimateHypotheses
variable {S : ConformalStructureData B} {Ω Y : Set X} {ζ lam : X → ℝ} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)}
  {C j R K₁ W ε v δ₁ δ δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} {c : Configuration 𝒜 2 2 RepresentationSpace}
  (H : IntegralEstimateHypotheses S Ω Y ζ lam Xp C j R K₁ W ε v δ₁ δ δ₀ n c)
include H

theorem continuous_stepCutoff_depth (b : ℝ) : Continuous fun p => stepCutoff b (S.depth p) :=
  Real.smoothTransition.continuous.comp (continuous_const.sub H.continuous_depth)
theorem continuous_smoothStepUp_depth (b : ℝ) : Continuous fun p => smoothStepUp b (S.depth p) :=
  Real.smoothTransition.continuous.comp ((continuous_const.mul (H.continuous_depth.sub continuous_const)).add
    continuous_const)
theorem continuous_weight : Continuous ζ := H.aPrioriHypotheses.quantitativeControl.contMDiff_cutoff.continuous
theorem tsupport_stepCutoff_mul_weight_sq_subset_domain (b : ℝ) : tsupport (fun p => stepCutoff b (S.depth p) * ζ p ^ 2) ⊆ Ω :=
  (tsupport_subset_tsupport_of_ne_zero (g := ζ) fun p hp h0 => hp (by simp [h0])).trans H.tsupport_weight_subset_domain

theorem cutoffDefectEnergy_le_of_eq_near [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact ScalarsCurrentsChartIndependent] [Fact SeedOrbitPolynomialBound] {c' : Configuration 𝒜 2 2 RepresentationSpace}
    (hcfg : S.metric.IsSmoothConfiguration c')
    (heq : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a x = 1 →
      c'.potential a x = c.potential a x ∧ c'.matterField a x = c.matterField a x) :
    S.cutoffDefectEnergy ζ (fun p => stepCutoff j (S.depth p)) c ≤ S.cutoffDefectEnergy ζ (fun p => stepCutoff (j + 3) (S.depth p)) c' := by
  unfold ConformalStructureData.cutoffDefectEnergy ConformalStructureData.weightedIntegral
  have hM := frameGeometry_integralProperties (B := B) S
  have hindep := (Fact.out : ScalarsCurrentsChartIndependent) δ₀ n H.tube X 𝒜 B S Ω H.admissible
  have h1 := hindep.1 c H.isSmoothConfiguration
  have h1' := hindep.1 c' hcfg
  have hu := fun b => (H.continuous_stepCutoff_depth b).mul (H.continuous_weight.pow 2)
  apply add_le_add
  · refine hM.integral_mono (h1.2.2 _ (hu j) (H.tsupport_stepCutoff_mul_weight_sq_subset_domain j)).1 (h1'.2.2 _ (hu (j + 3)) (H.tsupport_stepCutoff_mul_weight_sq_subset_domain _)).1
      fun a x hx => ?_
    show stepCutoff j (S.depth ((𝒜.chart a).symm x)) * ζ ((𝒜.chart a).symm x) ^ 2 * S.localDefectDensity c a x ≤
      stepCutoff (j + 3) (S.depth ((𝒜.chart a).symm x)) * ζ ((𝒜.chart a).symm x) ^ 2 * S.localDefectDensity c' a x
    rcases lt_or_ge (S.depth ((𝒜.chart a).symm x)) (j + 1) with hτ | hτ
    · obtain ⟨hA, hΦ⟩ := H.eventuallyEq_potential_matterField_of_depth_lt heq hx hτ
      rw [localDefectDensity_congr hA hΦ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (stepCutoff_mono (by linarith))
        (sq_nonneg _)) (localDefectDensity_nonneg _ _ _ _)
    · rw [stepCutoff_eq_zero_of_add_one_le hτ, zero_mul, zero_mul]
      exact mul_nonneg (mul_nonneg (stepCutoff_nonneg _ _) (sq_nonneg _)) (localDefectDensity_nonneg _ _ _ _)
  · refine hM.integral_mono (isContinuous_mul ((finiteAtlas_properties 𝒜).continuous_localize (H.continuous_stepCutoff_depth j)) h1.1)
      (isContinuous_mul ((finiteAtlas_properties 𝒜).continuous_localize (H.continuous_stepCutoff_depth (j + 3))) h1'.1) fun a x hx => ?_
    show stepCutoff j (S.depth ((𝒜.chart a).symm x)) * S.antiSelfDualFieldStrengthSq c a x ≤ stepCutoff (j + 3) (S.depth ((𝒜.chart a).symm x)) * S.antiSelfDualFieldStrengthSq c' a x
    rcases lt_or_ge (S.depth ((𝒜.chart a).symm x)) (j + 1) with hτ | hτ
    · obtain ⟨hA, -⟩ := H.eventuallyEq_potential_matterField_of_depth_lt heq hx hτ
      rw [antiSelfDualFieldStrengthSq_congr hA]
      exact mul_le_mul_of_nonneg_right (stepCutoff_mono (by linarith)) (sq_nonneg _)
    · rw [stepCutoff_eq_zero_of_add_one_le hτ, zero_mul]
      exact mul_nonneg (stepCutoff_nonneg _ _) (sq_nonneg _)

end IntegralEstimateHypotheses
end

end LocalIntegralEstimate
end MonopoleEquations
