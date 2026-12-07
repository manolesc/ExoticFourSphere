import MonopoleEquations.LinearizationLimits.OrthogonalToRangeSecondComponentBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem linearizedFieldEquations_potential_fst (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ)
    (α : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (h0 : p.extension.weightDeriv M z.configuration (fun a x => orthogonalSumMk (α a x) (0 : V)) = 0)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    (z.linearizedFieldEquations M τ (fun a x => orthogonalSumMk (α a x) (0 : V)) 0 a x).fst =
      (codiffSelfDualOperator (M.frame a) (adjointConnection (z.configuration.potential a)) (α a) x).snd -
        (p.wordCombinationDeriv M z.configuration z.curvatureParameter (fun a x => orthogonalSumMk (α a x) (0 : V)) a x).snd.snd := by
  simp [StabilizedConfiguration.linearizedFieldEquations, BlockWeightedExtension.curvatureEquationDeriv, ThickeningChoice.wordCombination, h0, scaledMomentMap_zero_left, scaledMomentMap_zero_right]

theorem linearizedFieldEquations_potential_snd (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ)
    (α : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    (z.linearizedFieldEquations M τ (fun a x => orthogonalSumMk (α a x) (0 : V)) 0 a x).snd =
      ∑ i, P.symbol i (P.infinitesimalAction (α a x i) (z.configuration.matterField a x)) := by
  simp [StabilizedConfiguration.linearizedFieldEquations, chiralOperator_zero]

theorem linearizedAdjointEquation_potential (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (α : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s)))
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    z.linearizedAdjointEquation M (fun a x => orthogonalSumMk (α a x) (0 : V)) 0 a x =
      -(∑ i, P.adjointSymbol i (P.infinitesimalAction (α a x i) (P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x))) -
        (p.wordCombinationDeriv M z.configuration z.spinorParameter (fun a x => orthogonalSumMk (α a x) (0 : V)) a x).fst := by
  simp [StabilizedConfiguration.linearizedAdjointEquation, ThickeningChoice.wordCombination, chiralOperatorAdjoint_zero]

theorem isContinuous_of_forall_eq {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (h : ∀ a x, g a x = f a x) : 𝒜.IsContinuous g := by
  have : g = f := by funext a x; exact h a x
  rw [this]; exact hf

theorem l2Inner_eq_sub_of_eq_sub [Fact IntegralPropertiesHold] (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f g g₁ g₂ : 𝒜.LocalFamily W} (h₁ : 𝒜.IsContinuous fun a x => ⟪f a x, g₁ a x⟫)
    (h₂ : 𝒜.IsContinuous fun a x => ⟪f a x, g₂ a x⟫) (h : ∀ a x, g a x = g₁ a x - g₂ a x) :
    M.l2Inner f g = M.l2Inner f g₁ - M.l2Inner f g₂ := by
  unfold CompatibleMetric.l2Inner; rw [← (integralProperties M.frameGeometry).integral_sub h₁ h₂]; congr 1; funext a x; rw [h, inner_sub_right]

theorem l2NormSq_le_sq_mul_of_norm_le_mul [Fact IntegralPropertiesHold] (M : CompatibleMetric B) {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W']
    {f : 𝒜.LocalFamily W} {g : 𝒜.LocalFamily W'} {K : ℝ}
    (hf : 𝒜.IsContinuous fun a x => ‖f a x‖) (hg : 𝒜.IsContinuous fun a x => ‖g a x‖) (hK : 0 ≤ K)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖f a x‖ ≤ K * ‖g a x‖) : M.l2NormSq f ≤ K ^ 2 * M.l2NormSq g := by
  have hG := integralProperties M.frameGeometry
  unfold CompatibleMetric.l2NormSq
  rw [← hG.integral_const_mul]
  refine hG.integral_mono (isContinuous_pow hf 2) (isContinuous_mul (isContinuous_const _) (isContinuous_pow hg 2)) fun a x hx => ?_
  have h0 : 0 ≤ ‖f a x‖ := norm_nonneg _
  calc ‖f a x‖ ^ 2 ≤ (K * ‖g a x‖) ^ 2 := pow_le_pow_left₀ h0 (h a x hx) 2
    _ = K ^ 2 * ‖g a x‖ ^ 2 := by ring

def cutoffCotangentGaugeAlgebraPart (M : CompatibleMetric B) (A : Fin 𝒜.numCharts → GaugePotential r s) (y : 𝒜.LocalFamily (EquationFibre r s V)) : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s)) :=
  𝒜.indicatorTarget fun a x => (M.localDeformationOperator A (fun a x => orthogonalSumMk (0 : V) (orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (y a x).fst)) a x).snd

def symbolNormMulActionNorm (P : QuaternionicRepresentation r s V) : ℝ := (∑ i, ‖P.symbol i‖) * ‖P.infinitesimalAction‖
def starSymbolNormMulActionNorm (P : QuaternionicRepresentation r s V) : ℝ := (∑ i, ‖P.adjointSymbol i‖) * ‖P.infinitesimalAction‖
theorem symbolNormMulActionNorm_nonneg : 0 ≤ symbolNormMulActionNorm P := by unfold symbolNormMulActionNorm; positivity
theorem starSymbolNormMulActionNorm_nonneg : 0 ≤ starSymbolNormMulActionNorm P := by unfold starSymbolNormMulActionNorm; positivity

end CokernelEstimates
end MonopoleEquations
