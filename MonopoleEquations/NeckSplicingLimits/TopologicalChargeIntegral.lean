import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargeIntegral

theorem chargeDensity_eq_factorNormSq_sub {r s : ℕ} (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    topologicalChargeDensity f F = factorNormSq f (selfDualComponents _ F) - factorNormSq f (antiSelfDualComponents _ F) := by
  unfold topologicalChargeDensity factorNormSq factorInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> ring

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem topologicalCharge_eq_integral_sub [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] (hv : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) (f : GaugeFactor r s) :
    8 * Real.pi ^ 2 * M.topologicalCharge f A = M.frameGeometry.integral (fun a x => factorNormSq f (selfDualFieldStrength (M.frame a) (A a) x)) -
      M.frameGeometry.integral (fun a x => factorNormSq f (antiSelfDualFieldStrength (M.frame a) (A a) x)) := by
  have hM := (‹Fact HasSmoothOperations›).out M (fun _ => 1) hv
  have hG := (‹Fact IntegralPropertiesHold›).out M.frameGeometry
  have hne : (8 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  unfold CompatibleMetric.topologicalCharge
  rw [mul_div_cancel₀ _ hne, ← hG.integral_sub (hM.isContinuous_factorNormSq_of_selfDual (hM.isSmoothSection_selfDualFieldStrength hA) f) (hM.isContinuous_factorNormSq_of_antiSelfDual (hM.isSmoothSection_antiSelfDualFieldStrength hA) f)]
  congr 1
  funext a x
  exact chargeDensity_eq_factorNormSq_sub f _

theorem norm_le_one_of_normSq_le_one [Fact IntegralPropertiesHold] {p : ThickeningChoice 𝒜 r s V} {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B)
    (z : StabilizedConfiguration 𝒜 r s V p.numWords) (h : z.normSq M ≤ 1) : ‖z.spinorParameter‖ ≤ 1 ∧ ‖z.curvatureParameter‖ ≤ 1 := by
  have hG := (‹Fact IntegralPropertiesHold›).out (M z.time).frameGeometry
  have h0 := hG.integral_nonneg (f := fun a x => ⟪(z.stabilizedSection M).1 a x, (z.stabilizedSection M).1 a x⟫)
    fun a x _ => real_inner_self_nonneg
  unfold StabilizedConfiguration.normSq ThickeningChoice.spinorParameterInner at h
  have e1 : ⟪(z.stabilizedSection M).2.1, (z.stabilizedSection M).2.1⟫ = ‖z.spinorParameter‖ ^ 2 := real_inner_self_eq_norm_sq _
  have e2 : ⟪(z.stabilizedSection M).2.2, (z.stabilizedSection M).2.2⟫ = ‖z.curvatureParameter‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [e1, e2] at h
  constructor <;> nlinarith [norm_nonneg z.spinorParameter, norm_nonneg z.curvatureParameter]

theorem volume_ofSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') : (M.ofSameSpinTransitions h).frameGeometry.frameVolumeMeasure = M.frameGeometry.frameVolumeMeasure := by
  simp only [OrthonormalFrameMetric.frameVolumeMeasure, CompatibleMetric.frameGeometry, CompatibleMetric.ofSameSpinTransitions]

theorem integral_ofSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') (F : 𝒜.LocalFamily ℝ) :
    (M.ofSameSpinTransitions h).frameGeometry.integral F = M.frameGeometry.integral F := by
  unfold OrthonormalFrameMetric.integral
  rw [volume_ofSameSpinTransitions]

theorem topologicalCharge_ofSameSpinTransitions_eq [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] (hv : P.IsQuaternionicUnitary) {B B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    (h : HasSameSpinTransitions B B') {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : (M.ofSameSpinTransitions h).IsConnection A) (f : GaugeFactor r s) :
    8 * Real.pi ^ 2 * (M.ofSameSpinTransitions h).topologicalCharge f A = M.frameGeometry.integral (fun a x => factorNormSq f (selfDualFieldStrength (M.frame a) (A a) x)) -
      M.frameGeometry.integral (fun a x => factorNormSq f (antiSelfDualFieldStrength (M.frame a) (A a) x)) := by
  rw [topologicalCharge_eq_integral_sub hv _ hA f, integral_ofSameSpinTransitions, integral_ofSameSpinTransitions]
  rfl

end TopologicalChargeIntegral
end MonopoleEquations
