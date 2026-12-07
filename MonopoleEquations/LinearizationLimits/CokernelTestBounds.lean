import MonopoleEquations.LinearizationLimits.OrthogonalToRangeSecondComponent
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

structure CokernelTestBounds (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ) (b κ Cw Cv C : ℝ) : Prop where
  matterBound_nonneg : 0 ≤ b
  couplingBound_nonneg : 0 ≤ κ
  weightBound_nonneg : 0 ≤ Cw
  volumeBound_nonneg : 0 ≤ Cv
  linearizationConstant_nonneg : 0 ≤ C
  norm_matterField_le : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖z.configuration.matterField a x‖ ≤ b
  norm_coupling_le : ‖τ‖ ≤ κ
  norm_parameter_le_one : ‖z.spinorParameter‖ ≤ 1
  norm_constraintParameter_le_one : ‖z.curvatureParameter‖ ≤ 1
  norm_weight_le : ‖p.extension.weightOperator (p.extension.blockSqNorms M z.configuration)‖ ≤ Cw
  volume_le : M.frameGeometry.integral (fun _ _ => 1) ≤ Cv
  linearizationBounds : LinearizationBounds M p z C

theorem chiralOperatorAdjoint_zero (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : P.chiralOperatorAdjoint e A 0 x = 0 := chiralOperatorAdjoint_fun_zero e A x

theorem linearizedFieldEquations_matter_fst (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ) (h : 𝒜.LocalFamily V)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    (z.linearizedFieldEquations M τ (fun a x => orthogonalSumMk (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (h a x)) 0 a x).fst =
      -P.scaledMomentMap τ (p.extension.weightOperator (p.extension.blockSqNorms M z.configuration) (h a x)) (z.configuration.matterField a x) -
        P.scaledMomentMap τ (p.extension.weightOperator (p.extension.blockSqNorms M z.configuration) (z.configuration.matterField a x)) (h a x) -
        P.scaledMomentMap τ (p.extension.weightDeriv M z.configuration (fun a x => orthogonalSumMk (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (h a x)) (z.configuration.matterField a x)) (z.configuration.matterField a x) -
        (p.wordCombinationDeriv M z.configuration z.curvatureParameter (fun a x => orthogonalSumMk (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (h a x)) a x).snd.snd := by
  simp [StabilizedConfiguration.linearizedFieldEquations, BlockWeightedExtension.curvatureEquationDeriv, ThickeningChoice.wordCombination, codiffSelfDualOperator, firstOrderOperator_zero]

theorem linearizedFieldEquations_matter_snd (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ) (h : 𝒜.LocalFamily V)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    (z.linearizedFieldEquations M τ (fun a x => orthogonalSumMk (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (h a x)) 0 a x).snd =
      P.chiralOperator (M.frame a) (z.configuration.potential a) (h a) x := by
  simp [StabilizedConfiguration.linearizedFieldEquations]

theorem linearizedAdjointEquation_matter (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (h : 𝒜.LocalFamily V)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    z.linearizedAdjointEquation M (fun a x => orthogonalSumMk (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (h a x)) 0 a x =
      -(p.wordCombinationDeriv M z.configuration z.spinorParameter (fun a x => orthogonalSumMk (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (h a x)) a x).fst := by
  simp [StabilizedConfiguration.linearizedAdjointEquation, ThickeningChoice.wordCombination, chiralOperatorAdjoint_zero]

theorem momentMapBoundConstant_nonneg : 0 ≤ momentMapBoundConstant P := Real.sqrt_nonneg _

theorem norm_scaledMomentMap_le_of_le (τ : GaugeFactor r s → ℝ) {v w : V} {κ Bv W0 : ℝ} (hτ : ‖τ‖ ≤ κ) (hv : ‖v‖ ≤ Bv)
    (hw : ‖w‖ ≤ W0) : ‖P.scaledMomentMap τ v w‖ ≤ momentMapBoundConstant P * (κ * Bv * W0) := by
  refine (norm_scaledMomentMap_le P τ v w).trans (mul_le_mul_of_nonneg_left ?_ momentMapBoundConstant_nonneg)
  have h1 : ‖τ‖ * ‖v‖ ≤ κ * Bv := mul_le_mul hτ hv (norm_nonneg _) ((norm_nonneg _).trans hτ)
  exact mul_le_mul h1 hw (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hτ) ((norm_nonneg _).trans hv))

theorem integral_const_sq [Fact IntegralPropertiesHold] (M : CompatibleMetric B) (c : ℝ) :
    M.frameGeometry.integral (fun (_ : Fin 𝒜.numCharts) (_ : RealFourSpace) => c ^ 2) = c ^ 2 * M.frameGeometry.integral (fun _ _ => 1) := by
  rw [← (integralProperties M.frameGeometry).integral_const_mul]; simp

theorem integral_zero_sq [Fact IntegralPropertiesHold] (M : CompatibleMetric B) :
    M.frameGeometry.integral (fun (_ : Fin 𝒜.numCharts) (_ : RealFourSpace) => (0 : ℝ) ^ 2) = 0 := by
  have := integral_const_sq M 0; simpa using this

def cokernelTestConstant (P : QuaternionicRepresentation r s V) (b κ Cw Cv C : ℝ) : ℝ :=
  1 + C + 4 * (4 * (momentMapBoundConstant P * κ * Cw * b) ^ 2 + (momentMapBoundConstant P * κ * b ^ 2) ^ 2 * C * Cv + C)

end CokernelEstimates
end MonopoleEquations
